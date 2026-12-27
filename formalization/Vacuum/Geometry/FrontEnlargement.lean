module

public import Vacuum.Geometry.FrontFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enlarging one stereographic square costs at most 64 times its
companion's integral on the unit square. No derivative or norm on the
extra part of the enlarged square enters the estimate. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory
open scoped Topology

variable {E : Tetrad} {F : Scalar} {v : ℝ} {z : Point}

theorem inner : disk ⊆ square 2 := square_mono (show (1:ℝ) ≤ 2 by norm_num)

theorem det_lower (hz : z ∈ square 2) (hp : z ∈ punctured) :
    1 ≤ 64 * |(fderiv ℝ invert z).det| := by
  have ha (i : Fin 2) : z i ^ 2 ≤ 4 := by
    have hl : -2 ≤ z i := hz.1 i
    have hu : z i ≤ 2 := hz.2 i
    nlinarith
  have hb : radialSq z ≤ 8 := by unfold radialSq; linarith [ha 0,ha 1]
  have ht : 0 < radialSq z := hp
  rw [invert_det hp,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),← div_eq_mul_inv,
    le_div_iff₀ (pow_pos ht _)]
  nlinarith

theorem enlarge {G P Q : Point → ℝ} (hg : IntegrableOn G (square 2) volume)
    (hp : IntegrableOn P disk volume) (hq : IntegrableOn Q disk volume)
    (hn : ∀ y ∈ disk, 0 ≤ Q y)
    (h₁ : ∀ y ∈ disk, G y ≤ P y)
    (h₂ : ∀ y ∈ square 2, y ∉ disk → G y ≤ Q (invert y)) :
    (∫ z in square 2, G z) ≤ (∫ z in disk, P z) + 64 * (∫ z in disk, Q z) := by
  let S := square 2 \ disk
  have hs : MeasurableSet S := measurableSet_Icc.diff disk_measurable
  have hsp (a : Point) (h : a ∈ S) := (invert_disk_compl (z:=a) h.2)
  have hd : ∀ a ∈ S, HasFDerivWithinAt invert (fderiv ℝ invert a) S a := fun a h =>
    ((invert_reg (hsp a h).1 1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn invert S := by
    intro a ha b hb hab
    simpa only [invert_involutive (hsp a ha).1,
      invert_involutive (hsp b hb).1] using congrArg invert hab
  have hsub : invert '' S ⊆ disk := by rintro _ ⟨a,ha,rfl⟩; exact (hsp a ha).2
  have hh := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd hi Q).mp
    (hq.mono_set hsub)
  have htail : (∫ z in S, G z) ≤ 64 * (∫ z in disk, Q z) := by
    have he : (∫ z in invert '' S, Q z) ≤ ∫ z in disk, Q z :=
      setIntegral_mono_set hq ((ae_restrict_mem disk_measurable).mono hn)
        (Eventually.of_forall fun _ h => hsub h)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 64))
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hi,← integral_const_mul]
    apply setIntegral_mono_on (hg.mono_set sdiff_subset) (hh.const_mul 64) hs
    intro y hy
    rw [smul_eq_mul,← mul_assoc]
    exact (h₂ y hy.1 hy.2).trans (le_mul_of_one_le_left (hn _ (hsp y hy).2)
      (det_lower hy.1 (hsp y hy).1))
  rw [show S = square 2 \ disk from rfl,setIntegral_sdiff disk_measurable hg inner] at htail
  linarith only [htail,setIntegral_mono_on (hg.mono_set inner) hp disk_measurable h₁]

theorem div_cont {X : Point → Point} (h : ContDiffAt ℝ 1 X z) :
    ContinuousAt (div X) z := by
  have hd (i : Fin 2) : ContinuousAt (fun y => D (dir i) X y i) z :=
    continuousAt_pi.mp ((h.continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y:=dir i))) i
  unfold div
  simp only [Fin.sum_univ_two]
  exact (hd _).add (hd _)

theorem zero_flux (p : ℕ) (he : ∀ z ∈ square 2, ContDiffAt ℝ 1 (E 1) (place 0 v z))
    (hf : ∀ z ∈ square 2, ContDiffAt ℝ 1 F (place 0 v z)) :
    (∫ z in square 2, div (flux p E F v) z) = 0 := by
  let X := flux p E F v
  have hr (a : Point) (h : a ∈ square 2) : ContDiffAt ℝ 1 X a := flux_reg p (he a h) (hf a h)
  have hc : ContinuousOn X (square 2) := fun a h => (hr a h).continuousAt.continuousWithinAt
  have hd : ContinuousOn (div X) (square 2) := fun a h =>
    (div_cont (hr a h)).continuousWithinAt
  have hi : IntegrableOn (div X) (square 2) volume := hd.integrableOn_compact isCompact_Icc
  have hh : (∫ z in square 2, div X z) =
      ∑ i : Fin 2, (boundary X 2 i 2 - boundary X 2 i (-2)) :=
    integral_divergence_of_hasFDerivAt_off_countable (n:=1) _ _
      (corner_le (by norm_num : (0:ℝ) ≤ 2)) X (fderiv ℝ X) ∅ countable_empty hc
      (fun y hy => ((hr y ⟨fun i => (hy.1 i trivial).1.le,fun i => (hy.1 i trivial).2.le⟩
        ).differentiableAt one_ne_zero).hasFDerivAt) hi
  rw [hh]
  simp only [X,boundary_zero _ _ _ _ _ (by norm_num : (2:ℝ)^2 = 4),
    boundary_zero _ _ _ _ _ (by norm_num : (-2:ℝ)^2 = 4),sub_self,Finset.sum_const_zero]

end Vacuum.Geometry.Spin.Spherical.Round.Front
