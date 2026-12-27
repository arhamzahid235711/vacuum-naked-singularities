module

public import Vacuum.Geometry.PolarTerms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The model divergence coefficients follow from the brackets of a
parallel polar frame. In particular the polar frame has no requirement
to be normal on the sphere at the point of evaluation.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

structure PolarBrackets (E : Tetrad) (x : Vec) (U : Polar) : Prop where
  NL : br (E 0) (E 1) x = 0
  N₁ : br (E 0) (E 2) x = U.ρ • E 2 x
  N₂ : br (E 0) (E 3) x = U.ρ • E 3 x
  L₁ : br (E 1) (E 2) x = -U.ρ • E 2 x
  L₂ : br (E 1) (E 3) x = -U.ρ • E 3 x
  screen : br (E 2) (E 3) x = -U.p • E 2 x + -U.q • E 3 x

variable {M : Lorentz} {E : Tetrad} {x : Vec} {U : Polar}

def structureCoeff (M : Lorentz) (E : Tetrad) (x : Vec) (i j k : Slot) : ℝ :=
  M.g x (br (E i) (E j) x) (E k x)

theorem FrameAt.structure_eq (h : FrameAt M E x) (i j k : Slot) :
    structureCoeff M E x i j k = rot M E i j k x - rot M E j i k x := by
  rw [structureCoeff,M.br_eq h.here.inside,map_sub,sub_apply]
  rfl

theorem FrameAt.koszul (h : FrameAt M E x) (i j k : Slot) :
    rot M E i j k x =
      (structureCoeff M E x i j k - structureCoeff M E x j k i +
      structureCoeff M E x k i j)/2 := by
  rw [h.structure_eq,h.structure_eq,h.structure_eq,h.skew j i k,h.skew k j i,h.skew i k j]
  ring

def Polar.structureTable (U : Polar) : Slot → Slot → Slot → ℝ :=
  let T : Slot → ℝ := ![0,0,U.ρ,0]
  let S : Slot → ℝ := ![0,0,0,U.ρ]
  let P : Slot → ℝ := ![0,0,-U.p,-U.q]
  ![![0,0,T,S],![0,0,-T,-S],![-T,T,0,P],![-S,S,-P,0]]

theorem PolarBrackets.coeff_eq (b : PolarBrackets E x U) (h : FrameAt M E x)
    (i j k : Slot) : structureCoeff M E x i j k = U.structureTable i j k := by
  have hs (a d : Slot) : br (E a) (E d) x = -br (E d) (E a) x := by simp [br]
  have hr (a : Slot) : br (E a) (E a) x = 0 := sub_self _
  have he (u v : Slot) : M.g x (E u x) (E v x) = normalGram u v := h.here.gram u v
  have h₀ (a : Slot) : normalGram 2 a = ![0,0,1,0] a := rfl
  have h₁ (a : Slot) : normalGram 3 a = ![0,0,0,1] a := rfl
  fin_cases i <;> fin_cases j <;>
    simp [structureCoeff,hr,hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2,
      b.NL,b.N₁,b.N₂,b.L₁,b.L₂,b.screen,he,h₀,h₁,Polar.structureTable] <;>
    fin_cases k <;> simp

def Polar.model (U : Polar) : Slot → Coefficients :=
  ![⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,-U.ρ,0,U.ρ,0,U.p⟩,⟨0,0,-U.ρ,0,U.ρ,U.q⟩]

theorem PolarBrackets.model (b : PolarBrackets E x U) (h : FrameAt M E x) (i : Slot) :
    coeff M E x (E i x) = U.model i := by
  have he (j k : Slot) : connection M E x (E i x) j k =
      (U.structureTable i j k - U.structureTable j k i + U.structureTable k i j)/2 := by
    rw [← b.coeff_eq h,← b.coeff_eq h,← b.coeff_eq h]
    exact h.koszul _ _ _
  unfold coeff
  dsimp only
  simp only [he]
  fin_cases i <;> simp [Polar.model,Polar.structureTable] <;> ring

theorem PolarBrackets.polar (b : PolarBrackets E x U) (h : FrameAt M E x) :
    PolarAt M E x U := by
  refine ⟨h,?_,b.model h 1,b.model h 2,b.model h 3⟩
  intro i
  rw [h.expand_cov,b.model h]
  fin_cases i <;> simp [Polar.model,Coefficients.matrix,Fin.sum_univ_four]

end Vacuum.Geometry.Spin
