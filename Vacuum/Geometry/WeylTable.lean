module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Real null-frame reconstruction of the five complex Weyl components.
Slot order is N,L,e₁,e₂, and the six bivectors are NL, Ne₁, Ne₂, Le₁,
Le₂, e₁e₂. The null product is −2 and the real screen is orthonormal.
No spin-bundle hypothesis is needed for this change of variables.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

abbrev Slot := Fin 4
abbrev Blade := Fin 6
abbrev Tensor := Slot → Slot → Slot → Slot → ℝ
abbrev Pack := Fin 5 → ℂ

/-- These are precisely the curvature identities used in the reconstruction.
The geometric instance will come from the Lorentz chart. -/
structure Weyl (R : Tensor) : Prop where
  skew : ∀ i j k l, R i j k l = -R j i k l
  exchange : ∀ i j k l, R i j k l = R k l i j
  cyclic : ∀ i j k l, R i j l k + R j k l i + R k i l j = 0
  ricci : ∀ i j, -R 0 i 1 j - R 1 i 0 j + 2 * R 2 i 2 j + 2 * R 3 i 3 j = 0

def fstSlot : Blade → Slot := ![0,0,0,1,1,2]
def sndSlot : Blade → Slot := ![1,2,3,2,3,3]

def blade (R : Tensor) (i j : Blade) : ℝ :=
  R (fstSlot i) (sndSlot i) (fstSlot j) (sndSlot j)

def code : Slot → Slot → ℝ × Blade :=
  ![![(0,0),(1,0),(1,1),(1,2)],
    ![(-1,0),(0,0),(1,3),(1,4)],
    ![(-1,1),(-1,3),(0,0),(1,5)],
    ![(-1,2),(-1,4),(-1,5),(0,0)]]

/-- The convention is 2W₀=R(m,N,m,N) with m=e₁+i e₂. -/
def read (R : Tensor) : Pack :=
  ![⟨blade R 1 1, blade R 1 2⟩, ⟨blade R 0 1 / 2, blade R 0 2 / 2⟩,
    ⟨blade R 0 0 / 4, blade R 0 5 / 2⟩, ⟨-blade R 0 3 / 2, blade R 0 4 / 2⟩,
    ⟨blade R 3 3, -blade R 3 4⟩]

/-- Inverse transformation on every bivector, including the mixed normal entries. -/
def table (W : Pack) : Blade → Blade → ℝ :=
  ![![4*(W 2).re, 2*(W 1).re, 2*(W 1).im, -2*(W 3).re, 2*(W 3).im, 2*(W 2).im],
    ![2*(W 1).re, (W 0).re, (W 0).im, -(W 2).re, (W 2).im, (W 1).im],
    ![2*(W 1).im, (W 0).im, -(W 0).re, -(W 2).im, -(W 2).re, -(W 1).re],
    ![-2*(W 3).re, -(W 2).re, -(W 2).im, (W 4).re, -(W 4).im, -(W 3).im],
    ![2*(W 3).im, (W 2).im, -(W 2).re, -(W 4).im, -(W 4).re, -(W 3).re],
    ![2*(W 2).im, (W 1).im, -(W 1).re, -(W 3).im, -(W 3).re, -(W 2).re]]

def write (W : Pack) : Tensor := fun i j k l =>
  (code i j).1 * (code k l).1 * table W (code i j).2 (code k l).2

namespace Weyl

variable {R : Tensor} (h : Weyl R)
include h

theorem repeated (i k l : Slot) : R i i k l = 0 := by
  linear_combination (h.skew i i k l) / 2

theorem first_code (i j k l : Slot) :
    R i j k l = (code i j).1 * R (fstSlot (code i j).2) (sndSlot (code i j).2) k l := by
  fin_cases i <;> fin_cases j <;> simp [code,fstSlot,sndSlot,h.repeated] <;> apply h.skew

theorem reduce (i j k l : Slot) :
    R i j k l = (code i j).1 * (code k l).1 * blade R (code i j).2 (code k l).2 := by
  rw [h.first_code i j, h.exchange, h.first_code k l, h.exchange, ← mul_assoc]
  rfl

theorem blade_symm (i j : Blade) : blade R i j = blade R j i :=
  h.exchange _ _ _ _

theorem blade_ricci (i j : Slot) :
    -(code 0 i).1 * (code 1 j).1 * blade R (code 0 i).2 (code 1 j).2 -
     (code 1 i).1 * (code 0 j).1 * blade R (code 1 i).2 (code 0 j).2 +
     2 * ((code 2 i).1 * (code 2 j).1 * blade R (code 2 i).2 (code 2 j).2) +
     2 * ((code 3 i).1 * (code 3 j).1 * blade R (code 3 i).2 (code 3 j).2) = 0 := by
  have e := h.ricci i j
  simp only [h.reduce] at e
  rw [neg_mul,neg_mul]
  exact e

theorem blade_cycle : blade R 0 5 - blade R 1 4 + blade R 2 3 = 0 := by
  have e := h.cyclic 0 1 3 2
  rw [h.reduce, h.reduce, h.reduce] at e
  simp [code,h.blade_symm 4 1] at e
  linear_combination e

/-- Exactly ten unconstrained real entries remain. -/
theorem blade_table : blade R = table (read R) := by
  have u00 := h.blade_ricci 0 0
  have u01 := h.blade_ricci 0 1
  have u02 := h.blade_ricci 0 2
  have u03 := h.blade_ricci 0 3
  have u11 := h.blade_ricci 1 1
  have u12 := h.blade_ricci 1 2
  have u13 := h.blade_ricci 1 3
  have u22 := h.blade_ricci 2 2
  have u23 := h.blade_ricci 2 3
  have u33 := h.blade_ricci 3 3
  simp [code,h.blade_symm 3 1,h.blade_symm 3 2,h.blade_symm 4 2] at u00 u01 u02 u03 u11 u12 u13 u22 u23 u33
  have t13 : blade R 1 3 = -(blade R 0 0 / 4) := by
    linear_combination u01 / 4 - u22 / 4 + u33 / 4
  have t14 : blade R 1 4 = blade R 0 5 / 2 := by
    linear_combination (-u23 - h.blade_cycle) / 2
  have t15 : blade R 1 5 = blade R 0 2 / 2 := by linear_combination -u03 / 2
  have t22 : blade R 2 2 = -blade R 1 1 := by linear_combination u00 / 2
  have t23 : blade R 2 3 = -(blade R 0 5 / 2) := by
    linear_combination (-u23 + h.blade_cycle) / 2
  have t24 : blade R 2 4 = -(blade R 0 0 / 4) := by
    linear_combination u01 / 4 + u22 / 4 - u33 / 4
  have t25 : blade R 2 5 = -(blade R 0 1 / 2) := by linear_combination u02 / 2
  have t35 : blade R 3 5 = -(blade R 0 4 / 2) := by linear_combination -u13 / 2
  have t44 : blade R 4 4 = -blade R 3 3 := by linear_combination u11 / 2
  have t45 : blade R 4 5 = blade R 0 3 / 2 := by linear_combination u12 / 2
  have t55 : blade R 5 5 = -(blade R 0 0 / 4) := by
    linear_combination u01 / 4 + u22 / 4 + u33 / 4
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [table,read, h.blade_symm 1 0,h.blade_symm 2 0,h.blade_symm 2 1,
      h.blade_symm 3 0,h.blade_symm 3 1,h.blade_symm 3 2,
      h.blade_symm 4 0,h.blade_symm 4 1,h.blade_symm 4 2,h.blade_symm 4 3,
      h.blade_symm 5 0,h.blade_symm 5 1,h.blade_symm 5 2,h.blade_symm 5 3,h.blade_symm 5 4,
      t13,t14,t15,t22,t23,t24,t25,t35,t44,t45,t55] <;> ring

theorem reconstruct : R = write (read R) := by
  funext i j k l
  rw [h.reduce, h.blade_table, write]

end Weyl

theorem read_write (W : Pack) : read (write W) = W := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [read,blade,fstSlot,sndSlot,write,table,code]

end Vacuum.Geometry.Spin
