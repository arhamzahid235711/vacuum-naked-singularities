module

public import Vacuum.Geometry.FrameDivergence
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-!
Jacobi's formula for the determinant in the form needed for the
metric. Differentiating the alternating row map avoids normal
coordinates and avoids assuming an inverse matrix derivative rule.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

abbrev Rows := Fin 4 → Vec

namespace Rows

def det : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Vec) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    change Continuous (fun A : Rows => (Matrix.of A).det)
    exact Continuous.matrix_det continuous_id

def transpose : Rows →L[ℝ] Rows :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (coord i).comp (ContinuousLinearMap.proj j)

theorem det_eq (A : Rows) : det A = (Matrix.of A).det := rfl

@[simp] theorem transpose_entry (A : Rows) (i j : Fin 4) : transpose A i j = A j i := rfl

theorem transposed_det (A : Rows) : det (transpose A) = det A :=
  Matrix.det_transpose (Matrix.of A)

theorem D_transpose (A B : Rows) :
    det.linearDeriv (transpose A) (transpose B) = det.linearDeriv A B := by
  have e : det ∘ transpose = (det:Rows → ℝ) := funext transposed_det
  have he := (det.hasFDerivAt (transpose A)).comp A transpose.hasFDerivAt
  rw [e] at he
  exact DFunLike.congr_fun (he.unique (det.hasFDerivAt A)) B

/-- Left matrix multiplication as a sum of row vectors. -/
def mul (B A : Rows) : Rows := fun i => ∑ j, B i j • A j

theorem D_left (A B : Rows) :
    det.linearDeriv A (mul B A) = (∑ i, B i i) * det A := by
  rw [ContinuousMultilinearMap.linearDeriv_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact Matrix.det_updateRow_sum (Matrix.of A) i (B i)

/-- For G symmetric, dG=B·G+(B·G)ᵀ gives d(det G)=2 tr(B) det G,
including degenerate G. -/
theorem D_congruence (A B : Rows) (hs : transpose A = A) :
    det.linearDeriv A (mul B A + transpose (mul B A)) = 2 * (∑ i, B i i) * det A := by
  have he := D_transpose A (mul B A)
  rw [hs] at he
  rw [map_add,he,D_left]
  ring

end Rows
end Vacuum.Geometry
