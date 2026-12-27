module

public import Vacuum.Geometry.FrontTransport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An invariant curvature test at the smooth approximating fronts

We contract the matrix Riccati equation with the trace-free part of
the optical form. Every rotation term drops out. The resulting
inequality relates a scalar first derivative to the actual tangent
curvature components without a choice of polarization.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry Geometry.Spin

/-- The squared difference of the two diagonal components plus
the squared sum of the two off-diagonal components of R(i,L,j,L).
The null direction L is slot 1. -/
def tidalSquare (M : Lorentz) (E : Tetrad) (x : Vec) : ℝ :=
  let R := components M E x
  (R 2 1 2 1 - R 3 1 3 1)^2 + (R 2 1 3 1 + R 3 1 2 1)^2

private theorem sq_diff {f : Vec → ℝ} {x : Vec} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun t => f t ^ 2) x := by
  simp only [pow_two]
  exact hf.fun_mul hf

theorem D_half_square {f : Vec → ℝ} {x : Vec} (a : Vec) (hf : DifferentiableAt ℝ f x) :
    D a (fun y => (f y)^2 / 2) x = f x * D a f x := by
  rw [D_div (sq_diff hf),show (fun y => f y ^ 2) = (fun y => f y * f y)
    from funext fun _ => pow_two _]
  simp only [D,fderiv_fun_mul hf hf]
  change (f x * fderiv ℝ f x a + f x * fderiv ℝ f x a)/2 = _
  ring

theorem shear_square_transport {M : Lorentz} {E : Tetrad} {x : Vec} (h : FrontAt M E x) :
    D (E 1 x) (shearSquare M E) x =
      2 * (kappa M E x - trL M E x) * shearSquare M E x -
      (rot M E 2 1 2 x - rot M E 3 1 3 x) *
        (components M E x 2 1 2 1 - components M E x 3 1 3 1) -
      (rot M E 2 1 3 x + rot M E 3 1 2 x) *
        (components M E x 2 1 3 1 + components M E x 3 1 2 1) := by
  have he₂₂ := h.L_l (by decide : (2 : Slot) ≠ 0) (by decide : (2 : Slot) ≠ 0)
  have he₂₃ := h.L_l (by decide : (2 : Slot) ≠ 0) (by decide : (3 : Slot) ≠ 0)
  have he₃₂ := h.L_l (by decide : (3 : Slot) ≠ 0) (by decide : (2 : Slot) ≠ 0)
  have he₃₃ := h.L_l (by decide : (3 : Slot) ≠ 0) (by decide : (3 : Slot) ≠ 0)
  simp only [projected,h.diag,h.skew 1 3 2,zero_mul,sub_zero] at he₂₂ he₂₃ he₃₂ he₃₃
  have ha := (h.rot_diff 2 1 2).fun_sub (h.rot_diff 3 1 3)
  have hb := (h.rot_diff 2 1 3).fun_add (h.rot_diff 3 1 2)
  unfold shearSquare trL
  rw [D_add _ (div_diff (sq_diff ha) 2) (div_diff (sq_diff hb) 2),
    D_half_square _ ha,D_half_square _ hb,
    D_sub _ (h.rot_diff 2 1 2) (h.rot_diff 3 1 3),
    D_add _ (h.rot_diff 2 1 3) (h.rot_diff 3 1 2)]
  linear_combination
    (rot M E 2 1 2 x - rot M E 3 1 3 x) * (he₂₂ - he₃₃) +
    (rot M E 2 1 3 x + rot M E 3 1 2 x) * (he₂₃ + he₃₂)

theorem tidal_square_bound {M : Lorentz} {E : Tetrad} {x : Vec} (h : FrontAt M E x) :
    (D (E 1 x) (shearSquare M E) x -
      2 * (kappa M E x - trL M E x) * shearSquare M E x)^2 ≤
      2 * shearSquare M E x * tidalSquare M E x := by
  rw [shear_square_transport h]
  unfold tidalSquare shearSquare
  dsimp only
  exact (show ∀ u v a b c : ℝ, (c - u*a - v*b - c)^2 ≤
    2 * (u^2/2 + v^2/2) * (a^2+b^2) by
      intro u v a b c
      linarith only [sq_nonneg (u*b-v*a)]) _ _ _ _ _

end Vacuum.Global
