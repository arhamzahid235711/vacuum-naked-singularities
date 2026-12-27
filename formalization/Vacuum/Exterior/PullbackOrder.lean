module

public import Vacuum.Exterior.Propagator
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The highest angular derivative of one transport step

Separate the top coefficient before estimating. A bound with a
factorial or a norm of all derivatives in that coefficient would
not suffice to propagate decay to the last angular order.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Metric
open scoped NNReal

namespace Forward
open Vacuum.Flow

namespace JetsStep
variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set X} {n : ℕ}

def pull (P : X → E →L[ℝ] F) (φ : X → X) (f : X → E) (x : X) := P x (f (φ x))

def top (P : X → E →L[ℝ] F) (φ : X → X) (x : X) :
    (X →L[ℝ] E) →L[ℝ] X →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ X E F (P x)).comp
    ((ContinuousLinearMap.compL ℝ X X E).flip (fderiv ℝ φ x))

def lower (P : X → E →L[ℝ] F) (x : X) := (fderiv ℝ P x).flip

variable {P : X → E →L[ℝ] F} {φ : X → X} {f : X → E}

theorem pull_smooth (hP : ContDiff ℝ n P) (hφ : ContDiff ℝ n φ) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (pull P φ f) := hP.clm_apply (hf.comp hφ)

theorem top_smooth (hP : ContDiff ℝ n P) (hφ : ContDiff ℝ (n+1:ℕ) φ) :
    ContDiff ℝ n (top P φ) := by
  have hd : ContDiff ℝ n (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact ((ContinuousLinearMap.compL ℝ X E F).contDiff.comp hP).clm_comp
    ((ContinuousLinearMap.compL ℝ X X E).flip.contDiff.comp hd)

theorem lower_smooth (hP : ContDiff ℝ (n+1:ℕ) P) : ContDiff ℝ n (lower P) := by
  have hd : ContDiff ℝ n (fderiv ℝ P) := hP.fderiv_right (by simp)
  let T : (X →L[ℝ] E →L[ℝ] F) →L[ℝ] (E →L[ℝ] X →L[ℝ] F) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X E F).toContinuousLinearEquiv.toContinuousLinearMap
  have hT := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : WithTop ℕ∞))
    (E := X →L[ℝ] E →L[ℝ] F) (F := E →L[ℝ] X →L[ℝ] F) T
  exact hT.comp hd

theorem top_le (P : X → E →L[ℝ] F) (φ : X → X) (x : X) :
    ‖top P φ x‖ ≤ ‖P x‖ * ‖fderiv ℝ φ x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro L
  change ‖(P x).comp (L.comp _)‖ ≤ _
  refine ((P x).opNorm_comp_le _).trans ?_
  rw [mul_assoc, mul_comm _ ‖L‖]
  exact mul_le_mul_of_nonneg_left (L.opNorm_comp_le _) (norm_nonneg _)

theorem diff (hP : Differentiable ℝ P) (hφ : Differentiable ℝ φ) (hf : Differentiable ℝ f) :
    fderiv ℝ (pull P φ f) = pull (top P φ) φ (fderiv ℝ f) + pull (lower P) φ f := by
  funext x
  have he := fderiv_clm_apply (hP x) ((hf _).comp x (hφ x))
  rw [fderiv_comp x (hf _) (hφ x)] at he
  exact he


theorem estimate (hK : IsCompact K) (hP : ContDiff ℝ n P) (hφ : ContDiff ℝ n φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → E, ContDiff ℝ n f → ∀ x ∈ K,
      ∀ a : ℝ, 0 ≤ a → (∀ j < n, ‖iteratedFDeriv ℝ j f (φ x)‖ ≤ a) →
      ‖iteratedFDeriv ℝ n (pull P φ f) x‖ ≤
        ‖P x‖ * ‖fderiv ℝ φ x‖^n * ‖iteratedFDeriv ℝ n f (φ x)‖ + C*a := by
  induction n generalizing E F with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro f _ x _ a _ _
    rw [pow_zero,mul_one,zero_mul,add_zero,norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero]
    exact (P x).le_opNorm _
  | succ n ih =>
    have hPn : ContDiff ℝ n P := hP.of_le (by simp)
    have hφn : ContDiff ℝ n φ := hφ.of_le (by simp)
    have ht := top_smooth hPn hφ
    have hl := lower_smooth hP
    obtain ⟨C,hC,hc⟩ := ih ht hφn
    obtain ⟨D,hD,hd⟩ := ih hl hφn
    have hφ' : ContDiff ℝ n (fderiv ℝ φ) := hφ.fderiv_right (by simp)
    have hp : Continuous (lower P) := hl.continuous
    have hc₀ := Continuous.norm (f := lower P) hp
    have hq : Continuous (fun x => ‖lower P x‖ * ‖fderiv ℝ φ x‖^n) :=
      hc₀.mul (hφ'.continuous.norm.pow n)
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hq.continuousOn
    refine ⟨C + D + |B|,by positivity,?_⟩
    intro f hf x hx a ha hlow
    have hfn : ContDiff ℝ n f := hf.of_le (by simp)
    have hf' : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
    have h₁ := hc _ hf' x hx a ha (fun j hj => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hlow _ (Nat.succ_lt_succ hj))
    have h₂ := hd _ hfn x hx a ha (fun j hj => hlow _ (Nat.lt_succ_of_lt hj))
    rw [norm_iteratedFDeriv_fderiv] at h₁
    rw [← norm_iteratedFDeriv_fderiv,
      diff (hP.differentiable (by simp)) (hφ.differentiable (by simp))
        (hf.differentiable (by simp)),
      iteratedFDeriv_add_apply (pull_smooth ht hφn hf').contDiffAt
        (pull_smooth hl hφn hfn).contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have h₃ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (top_le P φ x) (pow_nonneg (norm_nonneg (fderiv ℝ φ x)) n))
      (norm_nonneg (iteratedFDeriv ℝ (n+1) f (φ x)))
    have h₄ := mul_le_mul
      (((le_abs_self _).trans (hB x hx)).trans (le_abs_self B))
      (hlow n (Nat.lt_succ_self _)) (norm_nonneg _) (abs_nonneg _)
    rw [pow_succ]
    linarith only [h₃,h₄]

end JetsStep
end Forward
end Vacuum.Exterior
