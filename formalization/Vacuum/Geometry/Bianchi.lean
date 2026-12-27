module

public import Vacuum.Geometry.Riemann
import Mathlib.Tactic.Abel

/-! The covariant second Bianchi identity in a C³ metric chart. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

variable (M : Lorentz) {x : Vec}

theorem Γ_c2 (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) :
    ContDiffAt ℝ 2 M.Γ x := by
  apply M.Γ_regular hx
  norm_num
  exact h₃

theorem D2Γ_swap (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) (a b c d : Vec) :
    D a (fun y => D b M.Γ y c d) x = D b (fun y => D a M.Γ y c d) x := by
  have h := M.Γ_c2 hx h₃
  have h' (k : Vec) := (M.isOpen.eventually_mem hx).mono fun _ hy =>
    (D_apply₂_const k (M.Γ_diff hy) c d).symm
  rw [D_congr (h' b) a, D_congr (h' a) b]
  exact D_swap a b ((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

theorem D_R (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) (a b c d : Vec) :
    D a (fun y => M.R y b c d) x =
      D a (fun y => D b M.Γ y c d) x - D a (fun y => D c M.Γ y b d) x +
      (D a M.Γ x b (M.Γ x c d) + M.Γ x b (D a M.Γ x c d)) -
      (D a M.Γ x c (M.Γ x b d) + M.Γ x c (D a M.Γ x b d)) := by
  have hΓ := M.Γ_diff hx
  have h (v : Vec) := hΓ.clm_apply (differentiableAt_const v)
  have j (v : Vec) := (h v).clm_apply (differentiableAt_const d)
  have dh (v w : Vec) := ((D_diff v (M.Γ_c2 hx h₃)).clm_apply
    (differentiableAt_const w)).clm_apply (differentiableAt_const d)
  have prod (v w : Vec) := (h v).clm_apply (j w)
  unfold R
  rw [D_sub a (((dh b c).fun_sub (dh c b)).fun_add (prod b c)) (prod c b),
    D_add a ((dh b c).fun_sub (dh c b)) (prod b c),
    D_sub a (dh b c) (dh c b), D_apply a (h b) (j c), D_apply a (h c) (j b),
    D_apply_const a hΓ b, D_apply_const a hΓ c,
    D_apply₂_const a hΓ c d, D_apply₂_const a hΓ b d]

/-- (∇a R)(b,c)d, including the connection on all four tensor indices. -/
def nablaR (x a b c d : Vec) : Vec :=
  D a (fun y => M.R y b c d) x + M.Γ x a (M.R x b c d) -
    M.R x (M.Γ x a b) c d - M.R x b (M.Γ x a c) d -
    M.R x b c (M.Γ x a d)

theorem second_bianchi (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (a b c d : Vec) :
    M.nablaR x a b c d + M.nablaR x b c a d + M.nablaR x c a b d = 0 := by
  unfold nablaR
  rw [M.D_R hx h₃, M.D_R hx h₃, M.D_R hx h₃,
    M.D2Γ_swap hx h₃ a b, M.D2Γ_swap hx h₃ b c, M.D2Γ_swap hx h₃ c a]
  simp only [R, map_add, map_sub, M.Γ_symm hx a b, M.Γ_symm hx b c, M.Γ_symm hx c a]
  abel

end Vacuum.Geometry.Lorentz
