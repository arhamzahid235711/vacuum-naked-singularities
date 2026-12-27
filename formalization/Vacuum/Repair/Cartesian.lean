module

public import Vacuum.Repair.Jets

/-!
# Reconstructing Fréchet derivatives and regularity from Cartesian jets
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {f : Scalar} {m : ℕ}

theorem linear_on_axis (L : Space →L[ℝ] ℝ) (x : Space) :
    L x = ∑ i : Index, x i * L (axis i) := by
  conv_lhs => rw [← axis_sum x]
  simp [map_sum]

theorem linear_sum (L : Space →L[ℝ] ℝ) :
    L = ∑ i : Index, L (axis i) • (EuclideanSpace.proj i : Space →L[ℝ] ℝ) := by
  ext x
  rw [linear_on_axis L]
  simp [mul_comm]

theorem linear_norm_le (L : Space →L[ℝ] ℝ) (M : Index → ℝ)
    (h : ∀ i, |L (axis i)| ≤ M i) : ‖L‖ ≤ ∑ i, M i := by
  refine L.opNorm_le_bound
    (Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (h i)) fun x => ?_
  rw [linear_on_axis, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, mul_comm]
  exact mul_le_mul (h i) (PiLp.norm_apply_le x i) (norm_nonneg _)
    ((abs_nonneg _).trans (h i))

theorem diff_norm_le (f : Scalar) (x : Space) (M : Index → ℝ)
    (h : ∀ i, |diff i f x| ≤ M i) : ‖fderiv ℝ f x‖ ≤ ∑ i, M i :=
  linear_norm_le _ M h

lemma contDiff_succ_of_diff (hf : Differentiable ℝ f)
    (h : ∀ i, ContDiff ℝ m (diff i f)) : ContDiff ℝ (m+1 : ℕ) f := by
  rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
  refine ⟨hf, by simp, ?_⟩
  have he : fderiv ℝ f = fun x => ∑ i : Index,
      diff i f x • (EuclideanSpace.proj i : Space →L[ℝ] ℝ) :=
    funext fun x => linear_sum _
  rw [he]
  exact ContDiff.sum fun i _ => (h i).smul_const _

lemma contDiff_of_jets (h₁ : ∀ w : Word, w.length ≤ m → Continuous (jet w f))
    (h₂ : ∀ w : Word, w.length < m → Differentiable ℝ (jet w f)) :
    ContDiff ℝ m f := by
  induction m generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact h₁ [] le_rfl
  | succ m ih =>
    refine contDiff_succ_of_diff (h₂ [] (by simp)) fun i => ih ?_ ?_
    · intro w hw
      have he := h₁ (w ++ [i]) (by simpa)
      rwa [jet_append] at he
    · intro w hw
      have he := h₂ (w ++ [i]) (by simpa)
      rwa [jet_append] at he

lemma finite_difference {x y : Space} {R : ℝ} (hr : 0 ≤ R) (hxy : ‖x-y‖ ≤ R)
    (hf : Differentiable ℝ f) (M : Index → ℝ)
    (h : ∀ i z, ‖x-z‖ ≤ R → |diff i f z| ≤ M i) :
    |f x - f y| ≤ (∑ i, M i) * ‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  apply (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun z _ => hf z) _ _ (mem_closedBall_self hr)
  swap
  · rwa [mem_closedBall, dist_comm, dist_eq_norm]
  intro z hz
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hz
  exact diff_norm_le f z M fun i => h i z hz

end Vacuum.Repair
