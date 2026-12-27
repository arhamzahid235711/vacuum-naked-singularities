module

public import Vacuum.Exterior.Front
public import Vacuum.Exterior.Volterra
public import Vacuum.Optical.Coercive
public import Vacuum.Geometry.ShearEnergy
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Unimodular transport for the outgoing conformal metric
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Sheet
open Vacuum.Exterior.ODE

variable {Y : ℝ} (h : 0 ≤ Y)

def budget (M : ODE.Path Y Screen) : ℝ :=
  ∫ t in (0:ℝ)..Y, 1 + ‖lift h M t‖^2

theorem nonnegative (M : ODE.Path Y Screen) : 0 ≤ budget h M :=
  intervalIntegral.integral_nonneg h fun t _ => by positivity

def left : ODE.Path Y Screen →L[ℝ] Coeff Y Screen :=
  ContinuousLinearMap.compLeftContinuous ℝ _ (ContinuousLinearMap.mul ℝ Screen)

theorem left_budget (M : ODE.Path Y Screen) : mass h (left M) ≤ budget h M := by
  refine intervalIntegral.integral_mono_on h
    ((lift_cont h (left M)).norm.intervalIntegrable _ _)
    ((continuous_const.add ((lift_cont h M).norm.pow 2)).intervalIntegrable _ _) ?_
  intro t _
  have hd : ‖lift h (left M) t‖ ≤ ‖lift h M t‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact norm_mul_le (lift h M t) x
  exact hd.trans (by nlinarith [sq_nonneg (‖lift h M t‖ - 1/2)])

def Q (M : ODE.Path Y Screen) : ODE.Path Y Screen := solution h (left M) 1

variable {M : ODE.Path Y Screen}

theorem Q_initial (hm : budget h M < 1) : Q h M ⟨0,le_rfl,h⟩ = 1 :=
  solution_initial h ((left_budget h M).trans_lt hm) _

theorem Q_deriv (hm : budget h M < 1) {t : ℝ} (ht : t ∈ Icc 0 Y) :
    HasDerivWithinAt (lift h (Q h M)) (lift h M t * lift h (Q h M) t) (Icc 0 Y) t := by
  rw [lift_val h M (⟨t,ht⟩ : Icc (0:ℝ) Y),
    lift_val h (Q h M) (⟨t,ht⟩ : Icc (0:ℝ) Y)]
  exact solution_deriv h ((left_budget h M).trans_lt hm) 1 ht

def transpose : Screen →L[ℝ] Screen :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap

def entry (i j : Fin 2) : Screen →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

theorem det_deriv {F : ℝ → Screen} {s : Set ℝ} {x : ℝ} {A : Screen}
    (hf : HasDerivWithinAt F (A * F x) s x) (ht : A.trace = 0) :
    HasDerivWithinAt (fun y => (F y).det) 0 s x := by
  have dh (i j : Fin 2) :
      HasDerivWithinAt (fun y => F y i j) ((A * F x) i j) s x :=
    (entry i j).hasFDerivAt.comp_hasDerivWithinAt x hf
  have H := ((dh 0 0).fun_mul (dh 1 1)).fun_sub ((dh 0 1).fun_mul (dh 1 0))
  simp only [Matrix.det_fin_two]
  convert! H using 1
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  rw [Matrix.trace_fin_two] at ht
  linear_combination (-(F x 0 0 * F x 1 1 - F x 0 1 * F x 1 0)) * ht


theorem Q_det (hm : budget h M < 1) (ht : ∀ t, (M t).trace = 0)
    (t : Icc (0:ℝ) Y) : (Q h M t).det = 1 := by
  have hder : ∀ x ∈ Icc (0:ℝ) Y,
      HasDerivWithinAt (fun y => (lift h (Q h M) y).det) ((fun _ => (0:ℝ)) x) (Icc 0 Y) x :=
    fun x hx => det_deriv (Q_deriv h hm hx) (ht _)
  have hd := increment t.2 hder continuousOn_const
  have hInit : lift h (Q h M) 0 = 1 := (lift_val h _ ⟨0,le_rfl,h⟩).trans (Q_initial h hm)
  simpa only [intervalIntegral.integral_zero, lift_val,hInit,Matrix.det_one,
    eq_comm (a := (0:ℝ)),sub_eq_zero] using hd

def shape (M : ODE.Path Y Screen) (g : Screen) : ODE.Path Y Screen :=
  (Q h M * ContinuousMap.const _ g) * (ContinuousLinearMap.compLeftContinuous ℝ _
    transpose (Q h M))

theorem shape_val (g : Screen) (t : Icc (0:ℝ) Y) :
    shape h M g t = Q h M t * g * (Q h M t).transpose := rfl

theorem shape_initial (hm : budget h M < 1) (g : Screen) :
    shape h M g ⟨0,le_rfl,h⟩ = g := by
  simp [shape_val,Q_initial h hm]

theorem shape_pos {g : Screen} (hg : g.PosDef)
    (hm : budget h M < 1) (ht : ∀ t, (M t).trace = 0)
    (t : Icc (0:ℝ) Y) : (shape h M g t).PosDef := by
  have hu : IsUnit (Q h M t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Q_det h hm ht t]; exact isUnit_one)
  rw [shape_val,← Matrix.conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hg

theorem shape_det (g : Screen) (hm : budget h M < 1) (ht : ∀ t, (M t).trace = 0)
    (t : Icc (0:ℝ) Y) : (shape h M g t).det = g.det := by
  simp [shape_val,Matrix.det_mul,Q_det h hm ht]

theorem shape_deriv {g : Screen} (hg : g.transpose = g) (hm : budget h M < 1)
    {t : ℝ} (hx : t ∈ Icc 0 Y) :
    HasDerivWithinAt (lift h (shape h M g))
      ((2:ℝ) • sym (lift h M t * lift h (shape h M g) t)) (Icc 0 Y) t := by
  have hf := Q_deriv h hm hx
  have hd : HasDerivWithinAt (fun y => (lift h (Q h M) y).transpose)
      ((lift h M t * lift h (Q h M) t).transpose) (Icc 0 Y) t :=
    transpose.hasFDerivAt.comp_hasDerivWithinAt t hf
  have hh := (hf.mul_const g).fun_mul hd
  change HasDerivWithinAt _ ((2:ℝ) • sym
    (lift h M t * (lift h (Q h M) t * g * (lift h (Q h M) t).transpose))) _ _
  convert! hh using 1
  simp only [sym,smul_smul,Matrix.transpose_mul,Matrix.transpose_transpose,hg,
    mul_assoc]
  norm_num

theorem Q_bound (hm : budget h M ≤ 1/4) :
    ‖(1:Screen)‖ / (1 - mass h (left M)) ≤ 2 := by
  have ha := (left_budget h M).trans hm
  have hn : ‖(1:Screen)‖^2 = 2 := by norm_num [Optical.frobenius_two]
  rw [div_le_iff₀ (by linarith : 0 < 1 - mass h (left M))]
  nlinarith

theorem Q_le (hm : budget h M ≤ 1/4) (x : Icc (0:ℝ) Y) : ‖Q h M x‖ ≤ 2 :=
  ((Q h M).norm_coe_le_norm _).trans
    ((norm_solution h ((left_budget h M).trans_lt (hm.trans_lt (by norm_num))) _).trans
      (Q_bound h hm))

theorem Q_diff (hm : budget h M ≤ 1/4) (x : Icc (0:ℝ) Y) :
    ‖Q h M x - 1‖ ≤ budget h M * 2 := by
  have ha := left_budget h M
  exact (deviation h (ha.trans_lt (hm.trans_lt (by norm_num))) _ _).trans
    (mul_le_mul ha (Q_bound h hm) (by
      have hb := ha.trans hm
      exact div_nonneg (norm_nonneg _) (by linarith)) (nonnegative h M))

theorem shape_le (hm : budget h M ≤ 1/4) (g : Screen) (x : Icc (0:ℝ) Y) :
    ‖shape h M g x‖ ≤ 4 * ‖g‖ := by
  rw [shape_val]
  refine (norm_mul_le _ _).trans ?_
  rw [Matrix.frobenius_norm_transpose]
  have hp := Q_le h hm x
  have hi := (norm_mul_le (Q h M x) g).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  exact (mul_le_mul hi hp (norm_nonneg _) (by positivity)).trans (by linarith)


theorem norm_adj (T : Screen) : ‖T.adjugate‖ = ‖T‖ := by
  have h₂ : ‖T.adjugate‖ ^ 2 = ‖T‖ ^ 2 := by
    simp [Optical.frobenius_two,Matrix.adjugate_fin_two]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂

theorem norm_inverse (T : Screen) : ‖T⁻¹‖ = ‖(T.det)⁻¹‖ * ‖T‖ := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv',norm_smul,norm_adj]

theorem shape_inverse_le (hm : budget h M ≤ 1/4)
    (ht : ∀ t, (M t).trace = 0) (g : Screen) (x : Icc (0:ℝ) Y) :
    ‖(shape h M g x)⁻¹‖ ≤ 4 * ‖g⁻¹‖ := by
  rw [norm_inverse,norm_inverse,shape_det h g (hm.trans_lt (by norm_num)) ht]
  exact (mul_le_mul_of_nonneg_left (shape_le h hm g x) (norm_nonneg _)).trans (by
    rw [mul_left_comm])

theorem shape_diff (hm : budget h M ≤ 1/4) (g : Screen) (x : Icc (0:ℝ) Y) :
    ‖shape h M g x - g‖ ≤ 6 * budget h M * ‖g‖ := by
  let q := Q h M x
  have he : shape h M g x - g =
      (q-1) * g * q.transpose + g * (q-1).transpose := by
    rw [shape_val]
    simp only [sub_mul,one_mul,Matrix.transpose_sub,Matrix.transpose_one,mul_sub,mul_one]
    change q * g * q.transpose - g = _
    abel
  rw [he]
  have hq := Q_diff h hm x
  have hp := Q_le h hm x
  have hi := (norm_mul_le (q-1) g).trans
    (mul_le_mul_of_nonneg_right hq (norm_nonneg g))
  have ht : ‖q.transpose‖ ≤ 2 := by rwa [Matrix.frobenius_norm_transpose]
  have ht' : ‖(q-1).transpose‖ ≤ budget h M * 2 := by
    rw [Matrix.frobenius_norm_transpose]; exact hq
  have hn := nonnegative h M
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hi ht (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ht' (norm_nonneg _)))).trans ?_)
  linarith

end Sheet
end Vacuum.Exterior
