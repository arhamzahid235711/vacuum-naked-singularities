module

public import Vacuum.Exterior.TensorJets

/-!
Trace and symmetry of the geometrically prescribed shear source
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Front
open Vacuum.Exterior.Angular Forward

variable {A : Front} {g : Screen}

theorem divergence_decomposition (A : Front) {y : Label} (hG : ∀ x, (A.g x).PosDef)
    (hd : DifferentiableAt ℝ A.g y) :
    2 * A.δ y = 2 * (jac A.b y).trace + ((A.g y)⁻¹ * D (A.b y) A.g y).trace := by
  have hg := hG y
  have hs (i : Idx) : dm A.g i 1 0 y = dm A.g i 0 1 y := by
    unfold dm
    rw [show (fun z => A.g z 1 0) = fun z => A.g z 0 1 from
      funext fun z => congrArg (fun H : Screen => H 0 1) (Sheet.trans _ (hG z))]
  have he : (A.g y)⁻¹ 1 0 = (A.g y)⁻¹ 0 1 :=
    congrArg (fun H : Screen => H 0 1) (Sheet.trans _ hg.inv)
  rw [Sheet.contract_trace hg]
  simp only [δ,divV,Γ,jac,Matrix.trace_fin_two,advect _ _ _ hd,Fin.sum_univ_two,he,hs]
  ring

theorem shear_trace (A : Front) {y : Label} (hG : ∀ x, (A.g x).PosDef)
    (hd : DifferentiableAt ℝ A.g y) :
    ((A.g y)⁻¹ * A.S y).trace = 0 := by
  have hg := hG y
  have h := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have he : ((A.g y)⁻¹ * (jac A.b y * A.g y)).trace = (jac A.b y).trace := by
    rw [← mul_assoc,Matrix.trace_mul_comm,← mul_assoc,Matrix.mul_nonsing_inv _ h,one_mul]
  rw [S,deformation,lie_formula A.b hd,mul_sub,Matrix.mul_smul,mul_add,mul_add,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_add,he,
    ← mul_assoc _ (A.g y),Matrix.nonsing_inv_mul _ h,one_mul,Matrix.trace_transpose,
    Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hh := A.divergence_decomposition hG hd
  unfold δ at hh
  linarith

theorem hat_sym (hg : g.PosDef) (h : Screen) : (hat g h).transpose = hat g h := by
  rw [hat, Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_transpose,Sheet.trans _ hg,add_comm h.transpose h]

theorem hat_trace (hg : g.PosDef) (h : Screen) : (g⁻¹ * hat g h).trace = 0 := by
  have he : (g⁻¹ * h.transpose).trace = (g⁻¹ * h).trace := by
    rw [← Matrix.trace_transpose,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv,Sheet.trans _ hg,Matrix.trace_mul_comm]
  rw [hat,mul_sub,mul_add,Matrix.trace_sub,Matrix.trace_add,he,Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  norm_num
  ring


/-- This calculation uses the metric and the definition of the source.
It does not appeal to a pre-existing stationary shear. -/
theorem source_algebra (A : Front) (hg : ∀ x, (A.g x).PosDef)
    (hd : Differentiable ℝ A.g) (x : Label) :
    (A.shearSource x).transpose = A.shearSource x ∧ tr A.g A.shearSource x = 0 := by
  constructor
  · have h : (A.S x).transpose = A.S x := by
      rw [S,deformation,Matrix.transpose_sub,Matrix.transpose_smul,
        A.lie_sym (fun z => Sheet.trans _ (hg z)), Sheet.trans _ (hg _)]
    erw [shearSource,Matrix.transpose_sub,Matrix.transpose_add,hat_sym (hg x),
      hat_sym (hg x),Matrix.transpose_smul,h]
  change (∑ i, ∑ j, (A.g x)⁻¹ i j * A.shearSource x i j) = 0
  erw [← Sheet.contract_trace (hg x),shearSource,mul_sub,mul_add,Matrix.mul_smul,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,hat_trace (hg _),hat_trace (hg _),
    A.shear_trace hg (hd _),smul_zero,sub_zero,zero_add]

end Front
end Vacuum.Exterior
