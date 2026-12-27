module

public import Vacuum.Geometry.SpinLie
public import Vacuum.Geometry.SpinDerivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Small Lorentz-algebra facts, including skewness of a differentiated
connection and the algebraic uniqueness step in infinitesimal
Levi-Civita invariance.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

open Filter
open scoped Topology

variable {A B : Mat}

theorem skew_zero : Skew 0 := by
  unfold Skew
  funext i j
  fin_cases i <;> fin_cases j <;> simp [project,Coefficients.matrix]

theorem Skew.add (ha : Skew A) (hb : Skew B) : Skew (A+B) := by
  rw [← ha,← hb]
  unfold Skew
  funext i j
  fin_cases i <;> fin_cases j <;> simp [project,Coefficients.matrix] <;> ring

theorem Skew.smul (ha : Skew A) (r : ℝ) : Skew (r • A) := by
  rw [← ha]
  unfold Skew
  funext i j
  fin_cases i <;> fin_cases j <;> simp [project,Coefficients.matrix] <;> ring

theorem skew_sum {ι : Type*} (s : Finset ι) {F : ι → Mat} (h : ∀ i, Skew (F i)) :
    Skew (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact skew_zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

def lowerMat (A : Mat) (i j : Slot) := ∑ k, A i k * normalGram k j

theorem Skew.lower (h : Skew A) (i j : Slot) :
    lowerMat A i j = -lowerMat A j i := by
  rw [← h]
  fin_cases i <;> fin_cases j <;>
    simp [lowerMat,Fin.sum_univ_four,normalGram,Coefficients.matrix]

theorem skew_symmetric_zero (H : Slot → Mat) (hs : ∀ i, Skew (H i))
    (ht : ∀ i j k, H i j k = H j i k) (i : Slot) : H i = 0 := by
  have hswap (a b c : Slot) : lowerMat (H a) b c = lowerMat (H b) a c := by
    unfold lowerMat
    simp only [ht a b]
  have hl (a b c : Slot) : lowerMat (H a) b c = 0 := by
    linear_combination (hswap a b c + (hs b).lower a c - hswap b c a -
      (hs c).lower b a + hswap c a b + (hs a).lower c b) / 2
  funext j k
  have h₀ := hl i j 0
  have h₁ := hl i j 1
  have h₂ := hl i j 2
  have h₃ := hl i j 3
  simp [lowerMat,Fin.sum_univ_four,normalGram] at h₀ h₁ h₂ h₃
  fin_cases k <;> simp [h₀,h₁,h₂,h₃]

def entry (A : Vec → Mat) (i j : Slot) (x : Vec) := A x i j

def Diff (A : Vec → Mat) (x : Vec) := ∀ i j, DifferentiableAt ℝ (entry A i j) x

def dMat (A : Vec → Mat) (v x : Vec) : Mat := fun i j => D v (entry A i j) x

theorem dMat_skew {A : Vec → Mat} {x : Vec} (h : ∀ᶠ y in 𝓝 x, Skew (A y))
    (hd : Diff A x) (v : Vec) : Skew (dMat A v x) := by
  unfold Skew
  funext i j
  have he : entry A i j =ᶠ[𝓝 x] (fun y => (project (A y)).matrix i j) :=
    h.mono fun y hy => congrFun (congrFun hy.symm i) j
  have ha := D_congr he v
  unfold entry at ha
  unfold Diff entry at hd
  fin_cases i <;> fin_cases j <;>
    simp [project,Coefficients.matrix,dMat,D_const,D_neg_real,
      D_div (hd _ _)] at ha ⊢ <;> exact ha.symm

def full (A : Mat) (s : ℝ) : Mat := fun i j => A i j + if i=j then s else 0

theorem Diff.full {A : Vec → Mat} {x : Vec} (hd : Diff A x) (s : ℝ) :
    Diff (fun y => Lie.full (A y) s) x :=
  fun i j => (hd i j).fun_add (differentiableAt_const _)

theorem d_full {A : Vec → Mat} {x : Vec} (hd : Diff A x) (s : ℝ) (i j : Slot) (v : Vec) :
    D v (fun y => full (A y) s i j) x = dMat A v x i j := by
  change D v (fun y => entry A i j y + if i=j then s else 0) x = _
  rw [D_add v (hd i j) (differentiableAt_const _),D_const,add_zero]
  rfl

theorem cross_full (A B : Mat) (s : ℝ) : cross (full A s) B = cross A B := by
  funext i j
  simp [cross,full,add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite]
  ring

theorem index_full (A : Mat) (s : ℝ) (T : Jet) (i : Slot) :
    indexAction (full A s) T i = indexAction A T i + s • T i := by
  simp [indexAction,full,add_smul,Finset.sum_add_distrib,ite_smul]

end Vacuum.Geometry.Spin.Lie
