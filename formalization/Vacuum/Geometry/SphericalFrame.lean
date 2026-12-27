module

public import Vacuum.Geometry.SphericalMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Compute the comparison-frame connection and both screen rotations
on the entire stereographic chart, including angular overlap regions.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Filter Set
open scoped Topology

variable {x : Vec}

theorem D_coord (x a : Vec) (i : Slot) : D a (fun y => y i) x = a i :=
  DFunLike.congr_fun (coord i).hasFDerivAt.fderiv a

theorem coord_diff (x : Vec) (i : Slot) : DifferentiableAt ℝ (fun y => y i) x :=
  (coord i).differentiableAt

theorem radius_diff (x : Vec) : DifferentiableAt ℝ radius x :=
  (coord_diff x 1).fun_sub (coord_diff x 0)

theorem D_radius (x a : Vec) : D a radius x = a 1 - a 0 := by
  unfold radius
  rw [D_sub _ (coord_diff x 1) (coord_diff x 0),D_coord,D_coord]

theorem factor_diff (x : Vec) : DifferentiableAt ℝ factor x := by
  unfold factor
  simp only [sq]
  have h (i : Slot) := (coord_diff x i).fun_mul (coord_diff x i)
  exact div_diff (((differentiableAt_const (1:ℝ)).fun_add (h 2)).fun_add (h 3)) 2

theorem D_factor (x a : Vec) : D a factor x = x 2 * a 2 + x 3 * a 3 := by
  have h (i : Slot) := (coord_diff x i).fun_mul (coord_diff x i)
  unfold factor
  simp only [sq]
  have k := (differentiableAt_const (1:ℝ)).fun_add (h 2)
  rw [D_div (k.fun_add (h 3)),D_add _ k (h 3),D_add _ (differentiableAt_const _) (h 2),
    D_const,D_product (coord_diff x 2) (coord_diff x 2),D_product (coord_diff x 3)
      (coord_diff x 3),D_coord,D_coord]
  ring

theorem speed_diff (hx : x ∈ region) : DifferentiableAt ℝ speed x :=
  (speed_regular hx 1).differentiableAt one_ne_zero

theorem D_speed (hx : x ∈ region) (a : Vec) :
    D a speed x = (x 2*a 2+x 3*a 3-speed x*(a 1-a 0))/radius x := by
  have he : (fun y => radius y * speed y) =ᶠ[𝓝 x] factor :=
    (region_open.eventually_mem hx).mono fun _ hy => radius_speed hy
  have hd := D_congr he a
  rw [D_product (radius_diff x) (speed_diff hx),D_radius,D_factor] at hd
  apply (eq_div_iff (radius_pos hx).ne').mpr
  linear_combination hd

theorem D_screen (hx : x ∈ region) (a : Vec) (i : Slot) :
    D a (fun y => speed y • axis i) x =
      ((x 2*a 2+x 3*a 3-speed x*(a 1-a 0))/radius x) • axis i := by
  rw [D_smul a (speed_diff hx) (differentiableAt_const _),D_const,D_speed hx,smul_zero,zero_add]

theorem brackets (hx : x ∈ region) : PolarBrackets field x (polar x) := by
  constructor
  · simp [field,br]
  · simp [field,br,D_screen hx,polar,smul_smul,div_eq_mul_inv,mul_comm]
  · simp [field,br,D_screen hx,polar,smul_smul,div_eq_mul_inv,mul_comm]
  · simp [field,br,D_screen hx,polar,smul_smul,div_eq_mul_inv,mul_comm]
  · simp [field,br,D_screen hx,polar,smul_smul,div_eq_mul_inv,mul_comm]
  · funext i
    fin_cases i <;> simp [field,br,D_screen hx,polar] <;> ring

theorem model (hx : x ∈ region) : PolarAt spacetime field x (polar x) :=
  (brackets hx).polar (frame hx).toFrameAt

end Vacuum.Geometry.Spin.Spherical
