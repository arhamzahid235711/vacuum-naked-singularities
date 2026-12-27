module

public import Vacuum.Fixed.ModeJet
public import Vacuum.Fixed.LowEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaunt coefficients and their exact support

In the invariant subspace the indices i,j,l denote degrees
2i,2j,2l. Orthogonality against lower-degree polynomials gives
the three triangle inequalities. A sup bound on the lower mode
and a single normalized moment estimate control the coefficient.
-/

@[expose] public section
noncomputable section
open Set Polynomial Real
namespace Vacuum.Fixed.Zonal

theorem moment_polynomial {p : ℝ[X]} {n : ℕ} (hp : p.degree < n) :
    moment (fun t => p.eval t) n = 0 := by
  have hm : p ∈ Submodule.span ℝ (leg '' Iio n) := by
    change p ∈ Submodule.span ℝ (sequence '' Iio n)
    rw [sequence.span_degreeLT (fun i _ =>
      isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (sequence.ne_zero i)))]
    exact mem_degreeLT.mpr hp
  clear hp
  induction hm using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,hi,rfl⟩ := hu
    change moment (wave i) n = 0
    rw [← mode_scale,moment_scale,moment_mode,ite_eq_right (ne_of_lt hi),mul_zero]
  | zero => simp [moment_zero]
  | add p q _ _ hp hq =>
    simp_rw [eval_add]
    rw [moment_add p.continuous.continuousOn q.continuous.continuousOn,hp,hq,add_zero]
  | smul a p _ hp =>
    simp_rw [eval_smul,smul_eq_mul]
    rw [moment_scale,hp,mul_zero]

abbrev base (i : ℕ) := mode (2*i)
def gaunt (i j l : ℕ) : ℝ := moment (fun t => base i t * base j t) (2*l)

structure Triangle (i j l : ℕ) : Prop where
  left : i ≤ j+l
  right : j ≤ i+l
  output : l ≤ i+j

variable {i j l : ℕ}

theorem gaunt_swap (i j l : ℕ) : gaunt i j l = gaunt j i l := by
  unfold gaunt
  simp_rw [mul_comm (base i _) (base j _)]

theorem gaunt_rotate (i j l : ℕ) : gaunt i j l = gaunt j l i := by
  have he : (fun t => base i t*base j t*base l t) =
      fun t => base j t*base l t*base i t := by funext t; ring
  unfold gaunt moment pair
  rw [he]

theorem gaunt_zero (h : i+j < l) : gaunt i j l = 0 := by
  have he : (fun t => base i t * base j t) =
      fun t => ((size (2*i))⁻¹ * (size (2*j))⁻¹) * (leg (2*i) * leg (2*j)).eval t := by
    funext t
    rw [eval_mul]
    unfold base mode wave
    ring
  have hd : (leg (2*i) * leg (2*j)).degree < ↑(2*l) := by
    rw [degree_mul,degree_leg,degree_leg,← Nat.cast_add,Nat.cast_lt]
    omega
  rw [gaunt,he,moment_scale,moment_polynomial hd,mul_zero]

theorem gaunt_triangle (h : gaunt i j l ≠ 0) : Triangle i j l := by
  refine ⟨le_of_not_gt ?_,le_of_not_gt ?_,le_of_not_gt (fun hh => h (gaunt_zero hh))⟩
  · exact fun hh => h ((gaunt_rotate i j l).trans (gaunt_zero hh))
  exact fun hh => h ((gaunt_swap i j l).trans ((gaunt_rotate j i l).trans (gaunt_zero hh)))

theorem gaunt_left (i j l : ℕ) : |gaunt i j l| ≤ 2*(i:ℝ)+1 := by
  have hc : ContinuousOn (fun t => base i t * base j t) heights :=
    (mode_cont _).mul (mode_cont _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (moment_bound hc (2*l)).trans
  have h₁ := hc.mul hc
  have h₂ : ContinuousOn (fun t => (2*(i:ℝ)+1)^2 * (base j t*base j t)) heights :=
    ((mode_cont _).mul (mode_cont _)).const_mul _
  have he := intervalIntegral.integral_mono_on ordered (int_of_cont h₁) (int_of_cont h₂)
    (fun t ht => by
      have hb := mode_bound (2*i) t ht
      push_cast at hb
      change base i t*base j t*(base i t*base j t) ≤ _
      rw [mul_mul_mul_comm,← sq,← sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb _)
        (mul_self_nonneg _))
  rw [intervalIntegral.integral_const_mul] at he
  apply (mul_le_mul_of_nonneg_left he area_pos.le).trans
  rw [mul_left_comm]
  change _ * pair (base j) (base j) ≤ _
  rw [unit_norm,mul_one]

theorem gaunt_right (i j l : ℕ) : |gaunt i j l| ≤ 2*(j:ℝ)+1 := by
  rw [gaunt_swap]; exact gaunt_left _ _ _

end Vacuum.Fixed.Zonal
