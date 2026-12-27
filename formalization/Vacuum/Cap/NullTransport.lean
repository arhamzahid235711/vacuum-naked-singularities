module

public import Vacuum.Cap.WeylStress

/-!
# Pointwise isometry and transfer of curvature endomorphisms

This change of basis compares two possibly distinct events. The
Jacobian of the coordinate identification need not be the isometry
that identifies the two orthonormal frames.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Observer

open Geometry Spin

def carry (M : Lorentz) (E F : Tetrad) (x y : Vec) : Operator :=
  (-1/2:ℝ) • (((M.g x).flip (E 1 x)).smulRight (F 0 y)) +
  (-1/2:ℝ) • (((M.g x).flip (E 0 x)).smulRight (F 1 y)) +
  ((M.g x).flip (E 2 x)).smulRight (F 2 y) +
  ((M.g x).flip (E 3 x)).smulRight (F 3 y)

theorem carried (M : Lorentz) (E F : Tetrad) (x y v : Vec) :
    carry M E F x y v = (-M.g x v (E 1 x) / 2) • F 0 y +
      (-M.g x v (E 0 x) / 2) • F 1 y +
      M.g x v (E 2 x) • F 2 y + M.g x v (E 3 x) • F 3 y := by
  simp [carry,smul_smul,div_eq_mul_inv,mul_comm]

variable {M N : Lorentz} {E F : Tetrad} {x y : Vec} (h : NullAt M E x) (g : NullAt N F y)
include h

theorem on_frame (F : Tetrad) (y : Vec) (i : Slot) :
    carry M E F x y (E i x) = F i y := by
  rw [carried]
  fin_cases i <;> simp [h.gram,normalGram]

include g

theorem cancel (u : Vec) :
    carry N F E y x (carry M E F x y u) = u := by
  rw [carried M E F]
  simp only [map_add,map_smul,on_frame g]
  exact (h.expand _).symm

omit g in
theorem adjoint (u v : Vec) :
    M.g x (carry N F E y x v) u = N.g y v (carry M E F x y u) := by
  rw [M.g_symm h.inside,carried,carried]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem isometry (u v : Vec) :
    N.g y (carry M E F x y u) (carry M E F x y v) = M.g x u v := by
  rw [← adjoint h,cancel h g]

def pull (M N : Lorentz) (E F : Tetrad) (x y : Vec) (A : Operator) : Operator :=
  (carry N F E y x).comp (A.comp (carry M E F x y))

omit g in
theorem pulled (A : Operator) (u v : Vec) :
    M.form x (pull M N E F x y A) u v =
    N.form y A (carry M E F x y u) (carry M E F x y v) :=
  adjoint (N:=N) (F:=F) (y:=y) h v (A (carry M E F x y u))

theorem pull_skew {A : Operator} (ha : N.Skew y A) :
    M.Skew x (pull M N E F x y A) := by
  intro u v
  rw [M.g_symm h.inside u]
  change M.form x _ u v + M.form x _ v u = 0
  rw [pulled h,pulled h,ha.flip g.inside]
  exact neg_add_cancel _

end Vacuum.Cap.Observer
