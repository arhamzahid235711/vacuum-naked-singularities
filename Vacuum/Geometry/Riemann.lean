module

public import Vacuum.Geometry.Curvature
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Metric curvature symmetries, proved by differentiating compatibility. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

variable (M : Lorentz) {x : Vec}

theorem R_add_left (x a a' b c : Vec) :
    M.R x (a+a') b c = M.R x a b c + M.R x a' b c := by
  simp only [R, D, map_add, add_apply]
  abel

theorem R_smul_left (x : Vec) (s : ℝ) (a b c : Vec) :
    M.R x (s • a) b c = s • M.R x a b c := by
  simp only [R, D, map_smul, smul_apply, smul_sub, smul_add]

theorem R_add_mid (x a b b' c : Vec) :
    M.R x a (b+b') c = M.R x a b c + M.R x a b' c := by
  simp only [R, D, map_add, add_apply]
  abel

theorem R_smul_mid (x a : Vec) (s : ℝ) (b c : Vec) :
    M.R x a (s • b) c = s • M.R x a b c := by
  simp only [R, D, map_smul, smul_apply, smul_sub, smul_add]

theorem R_add_right (x a b c c' : Vec) :
    M.R x a b (c+c') = M.R x a b c + M.R x a b c' := by
  simp only [R, D, map_add]
  abel

theorem R_smul_right (x a b : Vec) (s : ℝ) (c : Vec) :
    M.R x a b (s • c) = s • M.R x a b c := by
  simp only [R, D, map_smul, smul_sub, smul_add]

/-- The curvature endomorphism whose trace is the Ricci tensor. -/
def REnd (x b c : Vec) : Vec →ₗ[ℝ] Vec where
  toFun := fun a => M.R x a b c
  map_add' := fun a a' => M.R_add_left x a a' b c
  map_smul' := fun s a => M.R_smul_left x s a b c

@[simp] theorem REnd_apply (x a b c : Vec) : M.REnd x b c a = M.R x a b c := rfl

theorem D2g (hx : x ∈ M.domain) (a b c d : Vec) :
    D a (fun y => D b M.g y c d) x =
      M.g x (M.Γ x a (M.Γ x b c)) d + M.g x (M.Γ x b c) (M.Γ x a d) +
        M.g x (D a M.Γ x b c) d +
      (M.g x (M.Γ x a c) (M.Γ x b d) + M.g x c (M.Γ x a (M.Γ x b d)) +
        M.g x c (D a M.Γ x b d)) := by
  have he : (fun y => D b M.g y c d) =ᶠ[𝓝 x]
      fun y => M.g y (M.Γ y b c) d + M.g y c (M.Γ y b d) :=
    (M.isOpen.eventually_mem hx).mono fun _ hy => M.compatibility hy b c d
  have hG (z : Vec) := ((M.Γ_diff hx).clm_apply (differentiableAt_const b)).clm_apply
    (differentiableAt_const z)
  have hg := M.g_diff hx
  have hc := differentiableAt_const (𝕜 := ℝ) (x := x) c
  have hd := differentiableAt_const (𝕜 := ℝ) (x := x) d
  rw [D_congr he a, D_add a ((hg.clm_apply (hG c)).clm_apply hd)
    ((hg.clm_apply hc).clm_apply (hG d)), D_apply₂ a hg (hG c) hd,
    D_apply₂ a hg hc (hG d), D_apply₂_const a (M.Γ_diff hx),
    D_apply₂_const a (M.Γ_diff hx), M.compatibility hx, M.compatibility hx]
  simp

theorem D2g_swap (hx : x ∈ M.domain) (a b c d : Vec) :
    D a (fun y => D b M.g y c d) x = D b (fun y => D a M.g y c d) x := by
  have h (k : Vec) : (fun y => D k M.g y c d) =ᶠ[𝓝 x]
      D k (fun y => M.g y c d) :=
    (M.isOpen.eventually_mem hx).mono fun _ hy =>
      (D_apply₂_const k (M.g_diff hy) c d).symm
  rw [D_congr (h b) a, D_congr (h a) b]
  exact D_swap a b (((M.regular x hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const)

/-- Skew-adjointness of the curvature endomorphism. -/
theorem R_adjoint (hx : x ∈ M.domain) (a b c d : Vec) :
    M.g x (M.R x a b c) d + M.g x c (M.R x a b d) = 0 := by
  have h := M.D2g_swap hx a b c d
  rw [M.D2g hx, M.D2g hx] at h
  simp only [R, map_sub, map_add, sub_apply, add_apply]
  linear_combination h

theorem rm_skew_last (hx : x ∈ M.domain) (a b c d : Vec) :
    M.rm x a b c d = - M.rm x a b d c := by
  have h := M.R_adjoint hx a b d c
  rw [M.g_symm hx d] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp] theorem R_radial_zero (hx : x ∈ M.domain) (a b c : Vec) :
    M.g x (M.R x a b c) c = 0 := by
  have h := M.R_adjoint hx a b c c
  rw [M.g_symm hx c] at h
  linear_combination h / 2

theorem rm_cyclic (hx : x ∈ M.domain) (a b c d : Vec) :
    M.rm x a b d c + M.rm x b c d a + M.rm x c a d b = 0 := by
  have h := congrArg (fun z => M.g x z d) (M.first_bianchi hx a b c)
  simpa [rm] using h

/-- Pair exchange, by the two skew symmetries and algebraic Bianchi. -/
theorem rm_exchange (hx : x ∈ M.domain) (a b c d : Vec) :
    M.rm x a b c d = M.rm x c d a b := by
  have h₁ := M.rm_cyclic hx a b c d
  have h₂ := M.rm_cyclic hx b c d a
  have h₃ := M.rm_cyclic hx c d a b
  have h₄ := M.rm_cyclic hx d a b c
  rw [M.rm_skew x c a, M.rm_skew_last hx a b] at h₁
  rw [M.rm_skew_last hx b c, M.rm_skew x d b] at h₂
  rw [M.rm_skew_last hx c d, M.rm_skew_last hx a c] at h₃
  rw [M.rm_skew_last hx d a, M.rm_skew_last hx b d] at h₄
  linear_combination (-h₁ - h₂ + h₃ + h₄) / 2

end Vacuum.Geometry.Lorentz
