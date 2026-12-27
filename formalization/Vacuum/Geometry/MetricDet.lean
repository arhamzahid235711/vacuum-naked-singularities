module

public import Vacuum.Geometry.Determinant
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The determinant of the coordinate metric, its sign from the tetrad
and its actual derivative from metric compatibility.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Matrix

def bilinearRows : Bilinear →L[ℝ] Rows :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (axis j) : Covec →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ Covec (axis i))

theorem bilinearRows_apply (B : Bilinear) (i j : Fin 4) :
    bilinearRows B i j = B (axis i) (axis j) := rfl

theorem rows_product (T : Rows) (B : Bilinear) (i j : Fin 4) :
    (Matrix.of T * Matrix.of (bilinearRows B) * (Matrix.of T)ᵀ) i j = B (T i) (T j) := by
  have he (k : Fin 4) : (Matrix.of T * Matrix.of (bilinearRows B)) i k = B (T i) (axis k) := by
    conv_rhs => rw [← vec_expand (T i)]
    simp only [Matrix.mul_apply,of_apply,bilinearRows_apply,map_sum,map_smul,
      sum_apply,smul_apply,smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [he,transpose_apply,of_apply]
  exact Lorentz.sum_diagonal _ _

namespace Lorentz

variable (M : Lorentz) {x : Vec}

def detG (x : Vec) : ℝ := Rows.det (bilinearRows (M.g x))

theorem tetrad_determinant (hx : x ∈ M.domain) :
    ∃ d : ℝ, d^2 * M.detG x = -1 := by
  obtain ⟨E,hE⟩ := M.tetrad x hx
  let T : Rows := fun i => E (axis i)
  have he : Matrix.of T * Matrix.of (bilinearRows (M.g x)) * (Matrix.of T)ᵀ =
      Matrix.diagonal sign := by
    ext i j
    rw [rows_product]
    change M.g x (E (axis i)) (E (axis j)) = _
    rw [hE,minkowski_axis,diagonal_apply,axis_apply]
    by_cases hij : i=j
    · simp [hij]
    · simp [hij,Ne.symm hij]
  have hd := congrArg Matrix.det he
  rw [det_mul,det_mul,det_transpose,det_diagonal] at hd
  refine ⟨(Matrix.of T).det,?_⟩
  rw [detG,Rows.det_eq]
  have hh : ∏ i : Fin 4, sign i = -1 := by simp [sign]
  rw [hh] at hd
  linear_combination hd

theorem detG_neg (hx : x ∈ M.domain) : M.detG x < 0 := by
  obtain ⟨d,hd⟩ := M.tetrad_determinant hx
  by_contra! h
  have he := mul_nonneg (sq_nonneg d) h
  linarith

theorem detG_regular (hx : x ∈ M.domain) : ContDiffAt ℝ 2 M.detG x := by
  have hd : ContDiffAt ℝ 2 (bilinearRows ∘ M.g) x :=
    bilinearRows.contDiff.contDiffAt.comp x (M.regular x hx)
  exact Rows.det.contDiff.contDiffAt.comp x hd

theorem detG_diff (hx : x ∈ M.domain) : DifferentiableAt ℝ M.detG x :=
  (M.detG_regular hx).differentiableAt (by norm_num)

def connectionRows (x a : Vec) : Rows := fun i => M.Γ x a (axis i)

theorem compatibility_rows (hx : x ∈ M.domain) (a : Vec) :
    let T := Rows.mul (M.connectionRows x a) (bilinearRows (M.g x))
    bilinearRows (D a M.g x) = T + Rows.transpose T := by
  let T := Rows.mul (M.connectionRows x a) (bilinearRows (M.g x))
  have he (i j : Fin 4) : T i j = M.g x (M.Γ x a (axis i)) (axis j) := by
    conv_rhs => rw [← vec_expand (M.Γ x a (axis i))]
    simp only [T,connectionRows,Rows.mul,Finset.sum_apply,Pi.smul_apply,
      bilinearRows_apply,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  funext i j
  change D a M.g x (axis i) (axis j) = T i j + T j i
  rw [he,he,M.compatibility hx,M.g_symm hx (axis i)]

theorem D_detG (hx : x ∈ M.domain) (a : Vec) :
    D a M.detG x = 2 * (∑ i, M.Γ x a (axis i) i) * M.detG x := by
  have hs : Rows.transpose (bilinearRows (M.g x)) = bilinearRows (M.g x) :=
    funext fun _ => funext fun _ => M.g_symm hx _ _
  have he := (Rows.det.hasFDerivAt (bilinearRows (M.g x))).comp x
    (bilinearRows.hasFDerivAt.comp x (M.g_diff hx).hasFDerivAt)
  have hd : D a M.detG x =
      Rows.det.linearDeriv (bilinearRows (M.g x)) (bilinearRows (D a M.g x)) :=
    DFunLike.congr_fun he.fderiv a
  rw [hd,M.compatibility_rows hx,Rows.D_congruence _ _ hs]
  rfl

end Lorentz
end Vacuum.Geometry
