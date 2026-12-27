module

public import Vacuum.Exterior.TensorAction

/-!
# Signed transport without differentiating the inverse metric

The metric evolves by a scalar under the same congruence as the
two tensor slots. Two trace identities convert this equality into
a bound on the mixed tensor in a fixed Euclidean coordinate norm.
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

open Sheet

variable {G g V H : Screen} {r : ℝ}

theorem dual_metric (hp : G.PosDef) (hg : g.PosDef) (hr : 0 < r)
    (he : V * g * V.transpose = r • G) :
    V.transpose * G⁻¹ * V = r • g⁻¹ := by
  have hu : IsUnit V.transpose := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have hd := (hp.smul hr).det_pos.ne'
    rw [← he, Matrix.det_mul] at hd
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd)
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg.det_pos.ne')).mul_left_inj.mp
  apply hu.mul_left_inj.mp
  rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    Matrix.smul_mul,one_mul,mul_assoc _ V,mul_assoc (V.transpose * G⁻¹),
    he,Matrix.mul_smul,mul_assoc, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),mul_one]

theorem trace_action (H : Screen) (hp : G.PosDef) (hg : g.PosDef) (hr : 0 < r)
    (he : V * g * V.transpose = r • G) :
    (G⁻¹ * (V * H * V.transpose)).trace = r * (g⁻¹ * H).trace := by
  rw [Matrix.trace_mul_cycle',← mul_assoc,← mul_assoc,dual_metric hp hg hr he,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

theorem energy_action (H : Screen) (hp : G.PosDef) (hg : g.PosDef) (hr : 0 < r)
    (he : V * g * V.transpose = r • G) :
    let B := G⁻¹ * (V * H * V.transpose)
    (B * B).trace = r^2 * (g⁻¹ * H * (g⁻¹ * H)).trace := by
  let B := G⁻¹ * (V * H * V.transpose)
  have hd : V.transpose * B = r • (g⁻¹ * H) * V.transpose := by
    dsimp [B]
    rw [← mul_assoc,← mul_assoc,← mul_assoc,dual_metric hp hg hr he, Matrix.smul_mul]
  change (B * (G⁻¹ * (V * H * V.transpose))).trace = _
  rw [← mul_assoc B, Matrix.trace_mul_cycle',← mul_assoc,← mul_assoc V.transpose B,hd,
    mul_assoc (r • _),mul_assoc (r • _),← mul_assoc _ V,dual_metric hp hg hr he]
  simp only [Matrix.smul_mul,Matrix.mul_smul, Matrix.trace_smul,smul_eq_mul,mul_assoc,pow_two]


def price (G : Screen) := Real.sqrt (‖G‖^2 / (2 * G.det))

theorem price_nonneg (G : Screen) : 0 ≤ price G := Real.sqrt_nonneg _

theorem mixed_bound (hp : G.PosDef) (hg : g.PosDef) (hr : 0 < r)
    (he : V * g * V.transpose = r • G)
    (hs : H.transpose = H) (ht : (g⁻¹ * H).trace = 0) :
    ‖G⁻¹ * (V * H * V.transpose)‖ ≤ price G * r * ‖g⁻¹ * H‖ := by
  let B := G⁻¹ * (V * H * V.transpose)
  have ht' : B.trace = 0 := by rw [show B.trace = _ from trace_action H hp hg hr he,ht,mul_zero]
  have hs' : (G*B).transpose = G*B := by
    unfold B
    rw [← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
      one_mul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hs,mul_assoc]
  have hq := Optical.shear_remainder (trans _ hp) hs' ht'
  have hl : 2 * G.det * ‖B‖^2 ≤ ‖G‖^2 * (B*B).trace := by
    rw [hq]
    exact le_add_of_nonneg_right (by positivity)
  have he' : (B*B).trace = _ := energy_action H hp hg hr he
  have hs₂ (U : Screen) : (U*U).trace ≤ ‖U‖^2 := by
    simp only [Optical.frobenius_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    nlinarith [sq_nonneg (U 0 1 - U 1 0)]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (price_nonneg _) hr.le)
    (norm_nonneg _))).mp
  have hd := hp.det_pos
  rw [mul_pow,mul_pow,price,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*G.det),mul_comm _ (2*G.det)]
  rw [he',← mul_assoc] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (hs₂ _) (by positivity))


variable {A : Front} {κ : ℝ} (S : A.Push κ)

structure Regular (A : Front) (κ : ℝ) : Prop where
  positive : ∀ y, (A.g y).PosDef
  metric : Differentiable ℝ A.g
  rate : Continuous (A.σ κ)
  slot : Continuous (A.spin κ)

theorem metric_frame (R : A.Regular κ) {t : ℝ} (ht : 0 ≤ t) (x : Label) :
    ∃ V : Screen, (∀ H, S.P t x H = V * H * V.transpose) ∧
      V * A.g (S.x t x) * V.transpose = weight S x t • A.g x := by
  obtain ⟨V,_,hV⟩ := tensor_action S R.slot x
  refine ⟨V t,fun H => ?_,?_⟩
  · rw [← hV t ht,congruence_apply]
  · have he := metric_action S R.positive R.metric R.rate x ht
    rwa [Travel.apply,← hV t ht,congruence_apply] at he

theorem transport_trace (R : A.Regular κ) {F : Two}
    (hF : ∀ z, Angular.tr A.g F z = 0) {t : ℝ} (ht : 0 ≤ t) (x : Label) :
    Angular.tr A.g (S.apply F t) x = 0 := by
  obtain ⟨V,hV,he⟩ := metric_frame S R ht x
  change (∑ i, ∑ j, (A.g x)⁻¹ i j * S.apply F t x i j) = 0
  rw [← contract_trace (R.positive x) (S.apply F t x),Travel.apply,hV,
    trace_action _ (R.positive x) (R.positive _) (Real.exp_pos _) he,
    contract_trace (R.positive _) (F (S.x t x))]
  exact mul_eq_zero_of_right _ (hF _)


theorem transport_bound (R : A.Regular κ) {F : Two} (hs : ∀ z, (F z).transpose = F z)
    (hF : ∀ z, Angular.tr A.g F z = 0) {d : ℝ} (hd : ∀ z, A.σ κ z ≤ -d)
    {t : ℝ} (ht : 0 ≤ t) (x : Label) :
    ‖(A.g x)⁻¹ * S.apply F t x‖ ≤ price (A.g x) * Real.exp (-d*t) *
      ‖(A.g (S.x t x))⁻¹ * F (S.x t x)‖ := by
  obtain ⟨V,hV,he⟩ := metric_frame S R ht x
  have ht' : ((A.g (S.x t x))⁻¹ * F (S.x t x)).trace = 0 :=
    (contract_trace (R.positive _) _).trans (hF _)
  rw [Travel.apply,hV]
  exact (mixed_bound (R.positive x) (R.positive _) (Real.exp_pos _) he (hs _) ht').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (weight_bound S R.rate hd x ht) (price_nonneg _)) (norm_nonneg _))

end Front
end Vacuum.Exterior
