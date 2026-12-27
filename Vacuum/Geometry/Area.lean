module

public import Vacuum.Geometry.ScreenCalc
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The area radius, conformal metric and the trace-free optical tensor.
No positivity of the matrix eigenvalues is needed here beyond det > 0.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

/-- Half the null expansion. -/
def rate (X : Screen) : ℝ := X.trace / 2

/-- Trace-free part in two dimensions, with one index raised. -/
def tf (X : Screen) : Screen := X - rate X • (1 : Screen)

theorem trace_tf (X : Screen) : (tf X).trace = 0 := by
  simp [tf, rate, Matrix.trace_fin_two]

theorem tf_sq (X : Screen) : tf X * tf X = rate (tf X * tf X) • (1 : Screen) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tf, rate, Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two] <;> ring

theorem rate_sq (X : Screen) : rate (X * X) = rate (tf X * tf X) + rate X ^ 2 := by
  simp [tf, rate, Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two]
  ring

theorem tf_mul_self (X : Screen) : tf (X * X) = (2 * rate X) • tf X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tf, rate, Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two] <;> ring

theorem tf_sub (X Y : Screen) : tf (X - Y) = tf X - tf Y := by
  ext i j
  simp [tf, rate, Matrix.trace_fin_two]
  ring

theorem tf_neg (X : Screen) : tf (-X) = -tf X := by
  ext i j
  simp [tf, rate, Matrix.trace_fin_two]
  ring

theorem area_pos {G : Screen} (hp : 0 < G.det) : 0 < area G :=
  Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hp)

theorem area_sq (G : Screen) : area G ^ 2 = Real.sqrt G.det :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem area_fourth {G : Screen} (hp : 0 ≤ G.det) : area G ^ 4 = G.det := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, area_sq, Real.sq_sqrt hp]

theorem det_conformal {G : Screen} (hp : 0 < G.det) : (conformal G).det = 1 := by
  have ha := (area_pos hp).ne'
  rw [conformal, Matrix.det_smul, Fintype.card_fin, ← area_fourth hp.le]
  field_simp

theorem area_conformal {G : Screen} (hp : 0 < G.det) :
    area G ^ 2 • conformal G = G := by
  rw [conformal, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (area_pos hp).ne'), one_smul]

theorem mixed_cancel {G : Screen} (h : G.det ≠ 0) (H : Screen) :
    G * mixed G H = H := Matrix.mul_nonsing_inv_cancel_left _ _ (IsUnit.mk0 _ h)

variable {G : ℝ → Screen} {H : Screen} {t : ℝ}

/-- Determinant derivative for the covariant metric variation 2H. -/
theorem det_rate (dG : HasScreenDerivAt G ((2 : ℝ) • H) t) (hn : (G t).det ≠ 0) :
    HasDerivAt (fun s => (G s).det) (4 * rate (mixed (G t) H) * (G t).det) t := by
  have hdet := dG.det
  have he := mixed_cancel hn H
  set X := mixed (G t) H
  rw [← he] at hdet
  convert hdet using 1
  simp [rate, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

/-- Actual derivative of the fourth root of the cut determinant. -/
theorem area_rate (dG : HasScreenDerivAt G ((2 : ℝ) • H) t) (hp : 0 < (G t).det) :
    HasDerivAt (area ∘ G) (rate (mixed (G t) H) * area (G t)) t := by
  have hd := ((det_rate dG hp.ne').sqrt hp.ne').sqrt (Real.sqrt_pos_of_pos hp).ne'
  have hn := (area_pos hp).ne'
  convert hd using 1 <;> try rfl
  change _ = 4 * _ * (G t).det / (2 * Real.sqrt (G t).det) / (2 * area (G t))
  rw [← area_sq, ← area_fourth hp.le]
  field_simp
  ring

theorem area_factor (dG : HasScreenDerivAt G ((2 : ℝ) • H) t) (hp : 0 < (G t).det) :
    HasDerivAt (fun s => (area (G s) ^ 2)⁻¹)
      (-(2 * rate (mixed (G t) H)) * (area (G t) ^ 2)⁻¹) t := by
  have hn := (area_pos hp).ne'
  have hd := ((area_rate dG hp).pow 2).inv (pow_ne_zero 2 hn)
  convert hd using 1 <;> try rfl
  simp only [Pi.pow_apply, Function.comp_apply]
  norm_num
  field_simp

/-- Conformal derivative, with no frame transport terms hidden in H. -/
theorem conformal_rate (dG : HasScreenDerivAt G ((2 : ℝ) • H) t) (hp : 0 < (G t).det) :
    HasScreenDerivAt (conformal ∘ G)
      ((2 : ℝ) • (conformal (G t) * tf (mixed (G t) H))) t := by
  have hd := dG.smul (area_factor dG hp)
  rw [conformal, tf, Matrix.smul_mul, mul_sub, mixed_cancel hp.ne' H,
    Matrix.mul_smul, mul_one]
  convert hd using 1 <;> try rfl
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply]
  ring

/-- The shear defined by differentiating c agrees with the geometric
trace-free part of the second form after raising its first index. -/
theorem cutShear_eq (dG : HasScreenDerivAt G ((2 : ℝ) • H) t) (hp : 0 < (G t).det) :
    cutShear G t = tf (mixed (G t) H) := by
  have h : IsUnit (conformal (G t)).det := by rw [det_conformal hp]; exact isUnit_one
  rw [cutShear, shear, (conformal_rate dG hp).sdiff_eq, Matrix.mul_smul,
    Matrix.nonsing_inv_mul_cancel_left _ _ h, smul_smul]
  norm_num

end Vacuum.Geometry
