module

public import Vacuum.Repair.Schauder
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.FinCases

/-!
# Spacelike data, Cartesian components and regularity

The lower-case met, curv, dg, ddg, dk fields are transposed components
as functions of the spatial point. All derivatives refer to the fixed
Euclidean chart, including when applied to tensor-valued fields.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

def eucl (i j : Index) : ℝ := if i = j then 1 else 0

lemma eucl_symm (i j : Index) : eucl i j = eucl j i := by simp [eucl, eq_comm]

@[simp] lemma eucl_self (i : Index) : eucl i i = 1 := by simp [eucl]

lemma eucl_sum (i : Index) (v : Shift) : ∑ j, eucl i j * v j = v i := by
  simp [eucl]

lemma eucl_sum' (i : Index) (v : Shift) : ∑ j, v j * eucl i j = v i := by
  simp [eucl]

namespace Data

instance : Zero Data := ⟨⟨0,0⟩⟩
instance : Add Data := ⟨fun D E => ⟨D.g+E.g,D.K+E.K⟩⟩
instance : Neg Data := ⟨fun D => ⟨-D.g,-D.K⟩⟩
instance : Sub Data := ⟨fun D E => ⟨D.g-E.g,D.K-E.K⟩⟩

def flat : Data := ⟨fun _ => eucl, 0⟩

def met (D : Data) (i j : Index) : Scalar := fun x => D.g x i j
def curv (D : Data) (i j : Index) : Scalar := fun x => D.K x i j
def dg (D : Data) (p i j : Index) : Scalar := diff p (D.met i j)
def dk (D : Data) (p i j : Index) : Scalar := diff p (D.curv i j)
def ddg (D : Data) (p q i j : Index) : Scalar := diff p (D.dg q i j)

@[simp] lemma met_add (D E : Data) (i j : Index) : (D+E).met i j = D.met i j + E.met i j := rfl
@[simp] lemma met_sub (D E : Data) (i j : Index) : (D-E).met i j = D.met i j - E.met i j := rfl
@[simp] lemma met_neg (D : Data) (i j : Index) : (-D).met i j = -D.met i j := rfl
@[simp] lemma met_zero (i j : Index) : (0:Data).met i j = 0 := rfl
@[simp] lemma met_flat (i j : Index) : flat.met i j = fun _ => eucl i j := rfl

@[simp] lemma curv_add (D E : Data) (i j : Index) :
    (D+E).curv i j = D.curv i j + E.curv i j := rfl
@[simp] lemma curv_sub (D E : Data) (i j : Index) :
    (D-E).curv i j = D.curv i j - E.curv i j := rfl
@[simp] lemma curv_neg (D : Data) (i j : Index) : (-D).curv i j = -D.curv i j := rfl
@[simp] lemma curv_zero (i j : Index) : (0:Data).curv i j = 0 := rfl
@[simp] lemma curv_flat (i j : Index) : flat.curv i j = 0 := rfl

@[ext] lemma ext {D E : Data} (h : ∀ i j, D.met i j = E.met i j)
    (h' : ∀ i j, D.curv i j = E.curv i j) : D = E := by
  have hg : D.g = E.g := funext fun x => funext fun i => funext fun j => congrFun (h i j) x
  have hk : D.K = E.K := funext fun x => funext fun i => funext fun j => congrFun (h' i j) x
  cases D; cases E
  simp_all

structure Regular (m : ℕ) (D : Data) : Prop where
  g : ∀ i j, ContDiff ℝ (m+2:ℕ) (D.met i j)
  K : ∀ i j, ContDiff ℝ (m+1:ℕ) (D.curv i j)

structure Smooth (D : Data) : Prop where
  g : ∀ i j, ContDiff ℝ ∞ (D.met i j)
  K : ∀ i j, ContDiff ℝ ∞ (D.curv i j)

def SymmAt (D : Data) (x : Space) : Prop :=
  (∀ i j, D.g x i j = D.g x j i) ∧ (∀ i j, D.K x i j = D.K x j i)

def matrix (D : Data) (x : Space) : Matrix Index Index ℝ := Matrix.of (D.g x)

def det (D : Data) : Scalar := fun x => (D.matrix x).det

def adj (D : Data) (i j : Index) : Scalar := fun x => (D.matrix x).adjugate i j

def inv (D : Data) (i j : Index) : Scalar :=
  fun x => (D.det x)⁻¹ * D.adj i j x

def positive (D : Data) (x : Space) : Prop :=
  ∀ v : Shift, v ≠ 0 → 0 < ∑ i, ∑ j, D.g x i j * v i * v j

lemma matrix_flat (x : Space) : flat.matrix x = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl

@[simp] lemma det_flat (x : Space) : flat.det x = 1 := by
  rw [det, matrix_flat, Matrix.det_one]

@[simp] lemma adj_flat (i j : Index) (x : Space) : flat.adj i j x = eucl i j := by
  rw [adj, matrix_flat, Matrix.adjugate_one, Matrix.one_apply]
  rfl

theorem inverse_left (D : Data) {x : Space} (hd : D.det x ≠ 0) (i j : Index) :
    ∑ k, D.inv i k x * D.g x k j = eucl i j := by
  have h := congrArg (fun A : Matrix Index Index ℝ => A i j) (Matrix.adjugate_mul (D.matrix x))
  change ((D.matrix x).adjugate * D.matrix x) i j =
    ((D.matrix x).det • (1:Matrix Index Index ℝ)) i j at h
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h
  change ∑ k, D.adj i k x * D.g x k j = D.det x * eucl i j at h
  simp only [inv, mul_assoc, ← Finset.mul_sum, h, inv_mul_cancel_left₀ hd]

theorem inverse_right (D : Data) {x : Space} (hd : D.det x ≠ 0) (i j : Index) :
    ∑ k, D.g x i k * D.inv k j x = eucl i j := by
  have h := congrArg (fun A : Matrix Index Index ℝ => A i j) (Matrix.mul_adjugate (D.matrix x))
  change (D.matrix x * (D.matrix x).adjugate) i j =
    ((D.matrix x).det • (1:Matrix Index Index ℝ)) i j at h
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h
  change ∑ k, D.g x i k * D.adj k j x = D.det x * eucl i j at h
  simp only [inv, mul_left_comm _ (D.det x)⁻¹, ← Finset.mul_sum, h, inv_mul_cancel_left₀ hd]

end Data
end Vacuum.Repair
