module

public import Vacuum.Geometry.WeylTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
The eight principal spin equations are explicit real contractions of
differential Bianchi, using the algebraic symmetries on each covariant
derivative of curvature. No spin differential equation is assumed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex

def Cyclic (S : Slot → Tensor) : Prop :=
  ∀ u i j k l, S u i j k l + S i j u k l + S j u i k l = 0

def alongL (W : Slot → Pack) (h : Fin 4) : ℂ :=
  W 1 h.castSucc - (W 2 h.succ + I * W 3 h.succ)

def alongN (W : Slot → Pack) (h : Fin 4) : ℂ :=
  W 0 h.succ - (W 2 h.castSucc - I * W 3 h.castSucc)

theorem written_principal (W : Slot → Pack) (b : Cyclic (fun d => write (W d))) :
    ∀ h, alongL W h = 0 ∧ alongN W h = 0 := by
  have a01 := b 0 1 2 0 1
  have a02 := b 0 1 2 0 2
  have a03 := b 0 1 2 0 3
  have a12 := b 0 1 2 1 2
  have a13 := b 0 1 2 1 3
  have a23 := b 0 1 2 2 3
  have b01 := b 0 1 3 0 1
  have b02 := b 0 1 3 0 2
  have b03 := b 0 1 3 0 3
  have b12 := b 0 1 3 1 2
  have b13 := b 0 1 3 1 3
  have b23 := b 0 1 3 2 3
  have c02 := b 0 2 3 0 2
  have c03 := b 0 2 3 0 3
  have d12 := b 1 2 3 1 2
  have d13 := b 1 2 3 1 3
  simp [write,code,table] at a01 a02 a03 a12 a13 a23 b01 b02 b03 b12 b13 b23 c02 c03 d12 d13
  intro h
  fin_cases h <;> constructor <;> apply Complex.ext <;>
    simp [alongL,alongN]
  · linear_combination (-a02 + b03) / 2
  · linear_combination (-a03 - b02) / 2
  · linear_combination -c03
  · linear_combination c02
  · linear_combination -a01 / 4 + b23 / 2
  · linear_combination -a23 / 2 - b01 / 4
  · linear_combination (-a02 - b03) / 2
  · linear_combination (-a03 + b02) / 2
  · linear_combination (a12 + b13) / 2
  · linear_combination (-a13 + b12) / 2
  · linear_combination -a01 / 4 - b23 / 2
  · linear_combination -a23 / 2 + b01 / 4
  · linear_combination -d13
  · linear_combination -d12
  · linear_combination (a12 - b13) / 2
  · linear_combination (-a13 - b12) / 2

theorem principal (S : Slot → Tensor) (h : ∀ d, Weyl (S d)) (b : Cyclic S) (k : Fin 4) :
    alongL (fun d => read (S d)) k = 0 ∧ alongN (fun d => read (S d)) k = 0 := by
  apply written_principal
  simp only [← (h _).reconstruct]
  exact b

end Vacuum.Geometry.Spin
