module

public import Vacuum.Geometry.ParallelFrame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Codazzi for a horizontal plane field. It need not be tangent to
surfaces. Only the L component of [eᵢ,eⱼ] is zero. The N component
multiplies ∇ₙ, which vanishes on the chosen frame.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

def Horizontal (i : Slot) : Prop := i = 2 ∨ i = 3

def Normal (i : Slot) : Prop := i = 0 ∨ i = 1

def orientation (i : Slot) : ℝ := if i = 0 then 1 else -1

/-- Horizontal covariant derivative of Q_{jk}=g(∇ⱼEₐ,Eₖ). -/
def projected (M : Lorentz) (E : Tetrad) (x : Vec) (i a j k : Slot) : ℝ :=
  D (E i x) (rot M E j a k) x -
    rot M E i j 2 x * rot M E 2 a k x - rot M E i j 3 x * rot M E 3 a k x -
    rot M E i k 2 x * rot M E j a 2 x - rot M E i k 3 x * rot M E j a 3 x

variable {M : Lorentz} {E : Tetrad} {x : Vec} {i j k a : Slot}

theorem FrameAt.raised_N (h : FrameAt M E x) (i j : Slot) :
    raised M E x i j 0 = -rot M E i j 1 x / 2 := by
  fin_cases j <;>
    simp [raised,coeff,Coefficients.matrix,rot,h.connection_diag,
      h.connection_skew _ 2 1,h.connection_skew _ 3 1]

theorem FrameAt.raised_L (h : FrameAt M E x) (i j : Slot) :
    raised M E x i j 1 = -rot M E i j 0 x / 2 := by
  fin_cases j <;>
    simp [raised,coeff,Coefficients.matrix,rot,h.connection_diag,
      h.connection_skew _ 1 0,h.connection_skew _ 2 0,h.connection_skew _ 3 0,neg_div]

theorem FrameAt.raised_e (h : FrameAt M E x) (i j : Slot) (hk : Horizontal k) :
    raised M E x i j k = rot M E i j k x := by
  rcases hk with rfl | rfl <;> fin_cases j <;>
    simp [raised,coeff,Coefficients.matrix,rot,h.connection_diag,h.connection_skew _ 3 2]

theorem OpticalAt.no_L (h : OpticalAt M E x) (i j : Slot) :
    raised M E x i j 1 - raised M E x j i 1 = 0 := by
  rw [h.raised_L,h.raised_L,h.skew i j 0,h.skew j i 0,h.rot_symm i j]
  ring

theorem FrameAt.normal_terms (h : FrameAt M E x) (i j k : Slot) (ha : Normal a) :
    raised M E x i k 0 * rot M E j a 0 x + raised M E x i k 1 * rot M E j a 1 x =
      -orientation a * boost M E j x * rot M E i a k x := by
  rw [h.raised_N,h.raised_L,h.skew i k 1,h.skew i k 0]
  rcases ha with rfl | rfl
  · rw [h.diag]
    simp [orientation,boost]
    ring
  · rw [h.diag,h.skew j 1 0]
    simp [orientation,boost]
    ring

/-- Identity G4 for n and l when i,j,k are horizontal. The expanded
formula in terms of the rotation coefficients holds for all slots. -/
theorem OpticalAt.codazzi (h : OpticalAt M E x) (ha : Normal a) :
    projected M E x i a j k - projected M E x j a i k +
      orientation a * (boost M E j x * rot M E i a k x - boost M E i x * rot M E j a k x) =
      components M E x i j k a := by
  have e := h.rotation i j a k
  simp only [Fin.sum_univ_four,h.parallel_here.rot_zero,h.no_L,
    h.normal_terms _ _ _ ha,h.raised_e _ _ (show Horizontal 2 from Or.inl rfl),
    h.raised_e _ _ (show Horizontal 3 from Or.inr rfl),mul_zero,zero_mul] at e
  unfold projected
  linear_combination e

end Vacuum.Geometry.Spin
