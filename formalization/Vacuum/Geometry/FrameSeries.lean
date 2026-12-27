module

public import Vacuum.Geometry.LieMatrices
public import Vacuum.Geometry.LieBracket
public import Vacuum.Geometry.FrameDivergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
Expansion, differentiation, and coefficient extraction for fields
written as linear combinations of a moving null frame.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

open Filter
open scoped Topology

def basis (E : Tetrad) (x : Vec) : (Slot → ℝ) →ₗ[ℝ] Vec where
  toFun a := ∑ j, a j • E j x
  map_add' := by
    intro a b
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,RingHom.id_apply]

theorem basis_apply (E : Tetrad) (x : Vec) (a : Slot → ℝ) :
    basis E x a = ∑ j, a j • E j x := rfl

def series (E : Tetrad) (A : Vec → Mat) (i : Slot) (x : Vec) : Vec :=
  basis E x (A x i)

variable {M : Lorentz} {E : Tetrad} {x : Vec} {A : Vec → Mat}

theorem basis_injective (h : NullAt M E x) : Function.Injective (basis E x) := by
  intro a b he
  have ht (i : Slot) := congrArg (fun v => M.g x v (E i x)) he
  have h₀ := ht 0
  have h₁ := ht 1
  have h₂ := ht 2
  have h₃ := ht 3
  simp [basis_apply,Fin.sum_univ_four,h.gram,normalGram] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃

theorem D_series (hd : Diff A x) (he : ∀ j, DifferentiableAt ℝ (E j) x) (i : Slot) (v : Vec) :
    D v (series E A i) x =
      (∑ j, A x i j • D v (E j) x) + basis E x (dMat A v x i) := by
  have hh (j : Slot) (_ : j ∈ Finset.univ) := (hd i j).fun_smul (he j)
  change D v (fun y => ∑ j, entry A i j y • E j y) x = _
  rw [D_sum v hh]
  simp only [D_smul v (hd i _) (he _),Finset.sum_add_distrib,basis_apply,dMat]
  rfl

theorem cov_series (M : Lorentz) (hd : Diff A x)
    (he : ∀ j, DifferentiableAt ℝ (E j) x) (i : Slot) (v : Vec) :
    M.cov id v (series E A i) x =
      (∑ j, A x i j • M.cov id v (E j) x) + basis E x (dMat A v x i) := by
  simp only [Lorentz.cov,D_series hd he]
  simp only [series,basis_apply,map_sum,map_smul,smul_add,Finset.sum_add_distrib]
  abel

theorem br_series (Z : Vec → Vec) (hd : Diff A x)
    (he : ∀ j, DifferentiableAt ℝ (E j) x) (i : Slot) :
    br (series E A i) Z x =
      (∑ j, A x i j • br (E j) Z x) - basis E x (dMat A (Z x) x i) := by
  simp only [br,D_series hd he]
  simp only [D,series,basis_apply,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]
  abel

theorem along_series (M : Lorentz) (Z : Vec → Vec) (E : Tetrad) (A : Vec → Mat)
    (i : Slot) (x : Vec) :
    M.along (series E A i) Z x = ∑ j, A x i j • M.along (E j) Z x := by
  change M.nabla Z x (series E A i x) = _
  rw [series,basis_apply,map_sum]
  simp only [map_smul]
  rfl

theorem along_congr_right (M : Lorentz) (X : Vec → Vec) {Y Z : Vec → Vec}
    (he : Y =ᶠ[𝓝 x] Z) : M.along X Y x = M.along X Z x := by
  simp only [Lorentz.along,Lorentz.cov,D_congr he,he.self_of_nhds]

theorem along_congr_left (M : Lorentz) {X Y : Vec → Vec} (he : X x = Y x) (Z : Vec → Vec) :
    M.along X Z x = M.along Y Z x := by
  simp only [Lorentz.along,he]

end Vacuum.Geometry.Spin.Lie
