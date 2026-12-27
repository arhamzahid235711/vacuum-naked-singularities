module

public import Vacuum.Analysis.Residual
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Pointwise bounds on all mixed derivatives

The exponential lemma gives constants independent of the base point,
also on strips tending to minus infinity in the logarithmic variable.
-/

@[expose] public section
noncomputable section

open Real

namespace Vacuum.Commutator

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure JetBound (n : ℕ) (f : E → F) (x : E) (H : ℝ) : Prop where
  regular : ContDiffAt ℝ n f x
  size : Bounds n f x H

variable {n : ℕ} {f : E → F} {g : E → F} {x : E} {H J : ℝ}

theorem JetBound.value (hf : JetBound n f x H) : ‖f x‖ ≤ H := by
  simpa using hf.size 0 (Nat.zero_le _)

theorem JetBound.nonneg (hf : JetBound n f x H) : 0 ≤ H :=
  (norm_nonneg _).trans hf.value

theorem JetBound.mono (hf : JetBound n f x H) (h : H ≤ J) : JetBound n f x J :=
  ⟨hf.regular,fun i hi => (hf.size i hi).trans h⟩

theorem JetBound.smooth (hf : JetBound n f x H) {i : ℕ} (hi : i ≤ n) :
    ContDiffAt ℝ i f x := hf.regular.of_le (by exact_mod_cast hi)

theorem JetBound.map (hf : JetBound n f x H) (L : F →L[ℝ] G) (hl : ‖L‖ ≤ J) :
    JetBound n (fun y => L (f y)) x (J * H) := by
  refine ⟨L.contDiff.contDiffAt.comp x hf.regular, fun i hi => ?_⟩
  apply (L.norm_iteratedFDeriv_comp_left (hf.smooth hi) le_rfl).trans
  exact mul_le_mul hl (hf.size _ hi) (norm_nonneg _) ((norm_nonneg _).trans hl)

theorem JetBound.sum (hf : JetBound n f x H) (hg : JetBound n g x J) :
    JetBound n (f + g) x (H + J) := by
  refine ⟨hf.regular.add hg.regular,fun i hi => ?_⟩
  rw [iteratedFDeriv_add_apply (hf.smooth hi) (hg.smooth hi)]
  exact (norm_add_le ..).trans (add_le_add (hf.size _ hi) (hg.size _ hi))

theorem JetBound.sub (hf : JetBound n f x H) (hg : JetBound n g x J) :
    JetBound n (f - g) x (H + J) := by
  refine ⟨hf.regular.sub hg.regular,fun i hi => ?_⟩
  rw [iteratedFDeriv_sub_apply (hf.smooth hi) (hg.smooth hi)]
  exact (norm_sub_le ..).trans (add_le_add (hf.size _ hi) (hg.size _ hi))

theorem JetBound.mul {u v : E → ℂ} (hu : JetBound n u x H) (hv : JetBound n v x J) :
    JetBound n (fun y => u y * v y) x (2^n * (H*J)) := by
  refine ⟨hu.regular.mul hv.regular,fun i hi => ?_⟩
  refine (point_product (hu.smooth hi) (hv.smooth hi) (M := H*J) ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
      (mul_nonneg hu.nonneg hv.nonneg))
  exact fun k hk => mul_le_mul (hu.size _ (hk.trans hi))
    (hv.size _ ((Nat.sub_le ..).trans hi)) (norm_nonneg _) hu.nonneg

theorem JetBound.scale {u : E → ℂ} (hu : JetBound n u x H) (c : ℂ) :
    JetBound n (c • u) x (‖c‖ * H) := by
  refine ⟨contDiffAt_const.smul hu.regular, fun i hi => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hu.smooth hi),norm_smul]
  exact mul_le_mul_of_nonneg_left (hu.size _ hi) (norm_nonneg _)

theorem JetBound.of_real {u : E → ℝ} (hu : JetBound n u x H) :
    JetBound n (fun y => (u y : ℂ)) x H := by
  have h : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (by intro y; change ‖(y:ℂ)‖ ≤ _; simp)
  simpa using (hu.map Complex.ofRealCLM h)

theorem exp_linear (L : E →L[ℝ] ℝ) (hl : ‖L‖ ≤ 1) :
    JetBound n (fun y => exp (L y)) x (exp (L x)) := by
  let F := fun y => exp (L y)
  have hs (j : ℕ) : ContDiffAt ℝ j F x := L.contDiff.exp.contDiffAt
  have he : fderiv ℝ F = (ContinuousLinearMap.toSpanSingleton ℝ L) ∘ F := by
    funext y
    exact (L.hasFDerivAt.exp (x := y)).fderiv
  refine ⟨hs n,fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j F x‖ ≤ _
  induction j with
  | zero => simp [F,abs_of_pos (exp_pos _)]
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv, he]
    apply ((ContinuousLinearMap.toSpanSingleton ℝ L).norm_iteratedFDeriv_comp_left
      (hs j) le_rfl).trans
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans (ih (Nat.le_of_succ_le hj))

end Vacuum.Commutator
