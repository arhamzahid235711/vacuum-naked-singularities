module

public import Vacuum.Repair.FamilyProduct

/-!
# Smooth state-dependent coefficients and their exact first spatial derivative
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι Ω : Type*} [Fintype ι]

def oneState (i : ι) : State ι := by
  classical
  exact Pi.single i 1

def componentD (f : State ι → ℝ) (i : ι) (u : State ι) : ℝ :=
  fderiv ℝ f u (oneState i)

lemma state_expand (u : State ι) : ∑ i, u i • oneState i = u := by
  classical
  funext j
  simp [Finset.sum_apply,oneState,Pi.single_apply]

structure Coeff (r : ℝ) (f : State ι → ℝ) : Prop where
  smooth : ∀ u, ‖u‖ ≤ r → ContDiffAt ℝ ∞ f u

variable {R r : ℝ} {f : State ι → ℝ} {U : Field ι}

namespace Coeff

lemma derivative (h : Coeff r f) (i : ι) : Coeff r (componentD f i) :=
  ⟨fun u hu => ((h.smooth u hu).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const⟩

lemma diff (h : Coeff r f) (u : State ι) (hu : ‖u‖ ≤ r) : DifferentiableAt ℝ f u :=
  (h.smooth u hu).differentiableAt (by simp)

lemma bounded (h : Coeff r f) : ∃ C ≥ (0:ℝ), ∀ u, ‖u‖ ≤ r → |f u| ≤ C := by
  have hc : ContinuousOn f (closedBall 0 r) := fun x hx =>
    (h.smooth x (by simpa using hx)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : State ι) r).exists_bound_of_continuousOn hc
  exact ⟨max C 0,le_max_right _ _,fun u hu => (hC u (by simpa using hu)).trans (le_max_left _ _)⟩

lemma lip (h : Coeff r f) :
    ∃ C ≥ (0:ℝ), ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → |f u-f v| ≤ C * ‖u-v‖ := by
  have hc : ContinuousOn (fderiv ℝ f) (closedBall 0 r) := fun x hx =>
    ((h.smooth x (by simpa using hx)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : State ι) r).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,fun u v hu hv => ?_⟩
  exact (convex_closedBall (0:State ι) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => h.diff x (by simpa using hx))
    (fun x hx => (hC x hx).trans (le_max_left _ _)) (by simpa using hv) (by simpa using hu)

lemma comp (h : Coeff r f) (hU : Slice R U) (hu : ∀ x, ‖atPoint U x‖ ≤ r) :
    ContDiff ℝ ∞ (f ∘ atPoint U) :=
  contDiff_iff_contDiffAt.mpr fun x => (h.smooth _ (hu x)).comp x hU.state_smooth.contDiffAt

lemma chain (h : Coeff r f) (hU : Slice R U) (hu : ∀ x, ‖atPoint U x‖ ≤ r) (p : Index) :
    Vacuum.Repair.diff p (f ∘ atPoint U) =
      fun x => ∑ i, componentD f i (atPoint U x) * Vacuum.Repair.diff p (U i) x := by
  funext x
  have hd := (h.diff _ (hu x)).hasFDerivAt.comp x
    ((hU.state_smooth.differentiable (by simp)) x).hasFDerivAt
  have he : fderiv ℝ (atPoint U) x (axis p) = fun i => Vacuum.Repair.diff p (U i) x := by
    unfold atPoint
    rw [fderiv_pi (φ := U) (fun i => (hU.smooth i).differentiable (by simp) x)]
    rfl
  rw [Vacuum.Repair.diff,hd.fderiv, ContinuousLinearMap.comp_apply,he]
  rw [← state_expand (fun i => Vacuum.Repair.diff p (U i) x),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

end Coeff

end Wave
end Vacuum.Repair
