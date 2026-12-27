module

public import Vacuum.Geometry.FrontSwitch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differential inequality on moving squares. The divergence of
the actual chart drift is signed, and its positive contribution is
charged against an old lower-order coefficient bound. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology

def charge (p : ℕ) (β : ℝ) (E : Tetrad) (F : Scalar) (x : Vec) :=
  16 * production p E F x + β * weighted p F x

variable {m : ℕ} {β v : ℝ} {E L : Tetrad} {F G : Scalar} {z : Point}

theorem weight_nonneg (p : ℕ) (F : Scalar) (hv : v ∈ doubled) (z : Point) :
    0 ≤ weighted p F (place 0 v z) :=
  mul_nonneg (pow_nonneg (zero_le_one.trans hv.1) _) (normSq_nonneg _)

theorem transport_le (p : ℕ) (he : FrameBand E β) (hf : WordBand 1 F)
    (hv : v ∈ doubled) (hs : z ∈ square 2) :
    rate p F v z + div (flux p E F v) z ≤ charge p β E F (place 0 v z) := by
  rw [transport _ (he.regular _ hv _ hs) (hf _ hv _) (he.tangent _ hv _ hs)
    (he.clock _ hv _ hs),charge]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (he.cost _ hv _ hs) (weight_nonneg _ _ hv _))
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (cutoff_range hs).1).trans
    (mul_le_mul_of_nonneg_right (cutoff_range hs).2 (le_max_right _ _))

theorem charge_le (p : ℕ) (hb : 0 ≤ β) (he : FrameBand E β) (hf : WordBand 1 F)
    (hv : v ∈ doubled) (hz : z ∈ disk) :
    charge p β E F (place 0 v z) ≤ bill p β E F (place 0 v z) := by
  unfold charge bill weighted
  rw [mul_assoc 16, mul_assoc β]
  refine add_le_add (mul_le_mul_of_nonneg_left (production_bound p
    ((hf v hv z).differentiableAt (by simp)) (he.clock _ hv _ (inner hz)) hv) (by norm_num)) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans hv.1) hv.2 _) (normSq_nonneg _)) hb

theorem rate_cont (p : ℕ) (hf : WordBand 1 F) (hv : v ∈ doubled) :
    ContinuousAt (fun w : ℝ × Point => rate p F w.1 w.2) (v,z) := by
  have hh : ContinuousAt (fun w : ℝ × Point => place 0 w.1 w.2) (v,z) := by
    unfold place
    fun_prop
  have hem := ((weighted_reg p (hf _ hv z)).continuousAt_fderiv one_ne_zero).clm_apply
    (continuousAt_const (y:=axis 1))
  exact ((cutoff_reg z).continuousAt.comp continuousAt_snd).mul (hem.comp (f:=fun w : ℝ × Point => place 0 w.1 w.2) hh)

theorem rate_finite (p : ℕ) (hf : WordBand 1 F) (hv : v ∈ doubled) :
    IntegrableOn (rate p F v) (square 2) volume := by
  refine ContinuousOn.integrableOn_compact isCompact_Icc (fun z _ => ?_)
  have hu : ContinuousAt (fun y : Point => (v,y)) z := by fun_prop
  exact ((rate_cont p hf hv).comp hu).continuousWithinAt

theorem differential (p : ℕ) (hb : 0 ≤ β) (he : FrameBand E β) (hl : FrameBand L β)
    (hf : WordBand 1 F) (hg : WordBand 1 G)
    (hj : Crosses E L) (h : Shared m F G) (hv : v ∈ Ioo 1 2) :
    (∫ z in square 2, rate p F v z) ≤
      slice 0 v (bill p β E F) + 64 * slice 0 v (bill p β L G) := by
  have ht : v ∈ doubled := Ioo_subset_Icc_self hv
  have hd : IntegrableOn (div (flux p E F v)) (square 2) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc fun _ hy =>
      (div_cont (flux_reg p (he.regular _ ht _ hy) (hf _ ht _))).continuousWithinAt
  have hr := rate_finite p hf ht
  conv_lhs => rw [← add_zero (∫ z in square 2, rate p F v z),
    ← zero_flux p (he.regular _ ht) (fun y _ => hf _ ht y),← integral_add hr hd]
  apply enlarge (hr.add hd) ((bill_cont p he hf).slice_finite ht)
    ((bill_cont p hl hg).slice_finite ht) (fun _ _ => bill_nonneg p hb _ _ _)
  · exact fun _ hy => (transport_le _ he hf ht (inner hy)).trans (charge_le _ hb he hf ht hy)
  intro y hy hp
  obtain ⟨hu,hi⟩ := invert_disk_compl (z:=y) hp
  refine (transport_le _ he hf ht hy).trans (le_trans ?_ (charge_le _ hb hl hg ht hi))
  rw [charge,charge,h.weight p ht hu,h.move p hf hg he hj hv hu hy]

end Vacuum.Geometry.Spin.Spherical.Round.Front
