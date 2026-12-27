module

public import Vacuum.Geometry.FrontCost
import Mathlib.Tactic.Linarith

/-! The transported angular energy along an arbitrary truncated
affine interval. The estimate is normalized so the initial energy
has coefficient exactly one, also at the upper clock endpoint. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology

def energy (p : ℕ) (F : Scalar) (v : ℝ) := ∫ z in square 2, density p F v z

variable {m : ℕ} {β v : ℝ} {E L : Tetrad} {F G : Scalar} {z : Point}

theorem density_finite (p : ℕ) (hf : WordBand 1 F) (hv : v ∈ doubled) :
    IntegrableOn (density p F v) (square 2) volume := by
  refine ContinuousOn.integrableOn_compact isCompact_Icc (fun z _ => ?_)
  exact ((cutoff_reg z).continuousAt.mul (((weighted_reg p (hf _ hv z)).continuousAt).comp
    (place_regular 0 v z 1).continuousAt)).continuousWithinAt

theorem density_rate (p : ℕ) (hf : WordBand 1 F) (hv : v ∈ doubled) (z : Point) :
    HasDerivAt (fun t => density p F t z) (rate p F v z) v := by
  have hh := ((weighted_reg p (hf _ hv z)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt v
    (travel_clock z v)
  exact hh.const_mul (cutoff z)

theorem density_ftc (p : ℕ) (hf : WordBand 1 F) (hv : v ∈ doubled) (z : Point) :
    (∫ t in Icc 1 v, rate p F t z) = density p F v z - density p F 1 z := by
  have hs : Icc 1 v ⊆ doubled := Icc_subset_Icc_right hv.2
  have hc : ContinuousOn (fun t => rate p F t z) (Icc 1 v) := by
    intro t ht
    have hu : ContinuousAt (fun s : ℝ => (s,z)) t := by fun_prop
    exact ((rate_cont p hf (hs ht)).comp (f:=fun s : ℝ => (s,z)) hu).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hv.1]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1
    (fun _ ht => (density_rate p hf (hs ht) z).continuousAt.continuousWithinAt)
    (fun _ ht => density_rate p hf (hs (Ioo_subset_Icc_self ht)) z)
    (hc.intervalIntegrable_of_Icc hv.1)

theorem rate_fubini (p : ℕ) (hf : WordBand 1 F) (hv : v ∈ doubled) :
    Integrable (Function.uncurry (rate p F))
      ((volume.restrict (Icc 1 v)).prod (volume.restrict (square 2))) := by
  rw [Measure.prod_restrict]
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
  rintro ⟨t,y⟩ ⟨ht,_⟩
  exact (rate_cont p hf (show t ∈ doubled from Icc_subset_Icc_right hv.2 ht)).continuousWithinAt

theorem energy_ftc (p : ℕ) (hf : WordBand 1 F) (hv : v ∈ doubled) :
    energy p F v - energy p F 1 = ∫ t in Icc 1 v, ∫ z in square 2, rate p F t z := by
  unfold energy
  rw [← integral_sub (density_finite p hf hv) (density_finite p hf (by constructor <;> norm_num)),
    integral_integral_swap (rate_fubini p hf hv)]
  exact setIntegral_congr_fun measurableSet_Icc fun z _ => (density_ftc p hf hv z).symm

theorem total_bill (p : ℕ) (hb : 0 ≤ β) (he : FrameBand E β) (hf : WordBand 1 F)
    (hv : v ∈ doubled) :
    (∫ t in Icc 1 v, slice 0 t (bill p β E F)) ≤ cutMass 0 (bill p β E F) := by
  rw [(bill_cont p he hf).mass]
  exact setIntegral_mono_set (bill_cont p he hf).rows (Eventually.of_forall fun _ =>
    setIntegral_nonneg disk_measurable (fun _ _ => bill_nonneg p hb _ _ _))
    (Eventually.of_forall fun _ h => Icc_subset_Icc_right hv.2 h)

theorem moving_front (p : ℕ) (hb : 0 ≤ β) (he : FrameBand E β) (hl : FrameBand L β)
    (hf : WordBand 1 F) (hg : WordBand 1 G) (hj : Crosses E L)
    (h : Shared m F G) (hv : v ∈ doubled) :
    energy p F v ≤ energy p F 1 +
      (cutMass 0 (bill p β E F) + 64 * cutMass 0 (bill p β L G)) := by
  rw [← sub_le_iff_le_add',energy_ftc p hf hv]
  refine le_trans ?_ (add_le_add (total_bill p hb he hf hv)
    (mul_le_mul_of_nonneg_left (total_bill p hb hl hg hv) (by norm_num : (0:ℝ) ≤ 64)))
  have hs : Icc 1 v ⊆ doubled := Icc_subset_Icc_right hv.2
  have hi := (bill_cont p he hf).rows.mono_set hs
  have hg' := ((bill_cont p hl hg).rows.mono_set hs).const_mul 64
  rw [← integral_const_mul,← integral_add hi hg']
  apply integral_mono_ae (rate_fubini p hf hv).integral_prod_left (hi.add hg')
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht =>
    differential p hb he hl hf hg hj h ⟨ht.1,ht.2.trans_le hv.2⟩

end Vacuum.Geometry.Spin.Spherical.Round.Front
