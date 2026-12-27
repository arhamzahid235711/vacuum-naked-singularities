module

public import Vacuum.Fixed.Meridian
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A pointwise remainder estimate for the meridian formula

The small quantities are unit meridional components. In particular
the bare coordinate derivatives of the displacement are not estimated
near the poles. There is no smallness hypothesis on its Laplacian.
-/

@[expose] public section
noncomputable section
open Real
namespace Vacuum.Fixed.Meridian

structure Small (e C φ D κ d Q A U T : ℝ) : Prop where
  limit : e ≤ 1/16
  expansion : |C-2| ≤ e
  conformal : |φ| ≤ e
  divergence : |D| ≤ e
  exponent : |κ| ≤ e
  displacement : |d| ≤ e
  gradient : |Q| ≤ e
  shift : |A| ≤ e
  deformation : |U| ≤ e
  torsion : |T| ≤ e

namespace Small
variable {e C φ D κ d Q A U T : ℝ}

private theorem within_one {x : ℝ} (h : |x| ≤ e) (he : e ≤ 1/16) : |x| ≤ 1 :=
  h.trans (by linarith)

private theorem short_exp {x : ℝ} (hx : |x| ≤ 1/4) :
    |exp x| ≤ 2 ∧ |exp x - 1| ≤ 2*|x| := by
  have h := Real.abs_exp_sub_one_le (show |x| ≤ 1 by linarith)
  exact ⟨by rw [abs_of_pos (Real.exp_pos _)]; linarith [(abs_le.mp h).2], h⟩

variable (H : Small e C φ D κ d Q A U T)
include H

theorem nonneg : 0 ≤ e := (abs_nonneg d).trans H.displacement

theorem lapse_error : |A*Q| ≤ e := by
  rw [abs_mul]
  exact (mul_le_mul H.shift (within_one H.gradient H.limit) (abs_nonneg _) H.nonneg).trans
    (by rw [mul_one])

theorem lapse_bounds : 1/2 ≤ 1+A*Q ∧ 1+A*Q ≤ 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp H.lapse_error
  constructor <;> linarith [H.limit]

/-- The undifferentiated C contributes the linear term −4d. -/
theorem scalar_remainder :
    |exp (-2*d)*((1+A*Q)*C) - C + 4*d| ≤ 14*e*|d| + 6*e*|Q| := by
  have hc : |C| ≤ 3 := by
    obtain ⟨ha,hb⟩ := abs_le.mp H.expansion
    rw [abs_le]
    constructor <;> linarith [H.limit]
  have hx : |-2*d| ≤ 1/4 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [H.displacement, H.limit]
  have h₁ : |exp (-2*d) - 1 - -2*d| ≤ 4*e*|d| := by
    apply (Real.abs_exp_sub_one_sub_id_le (hx.trans (by norm_num))).trans
    nlinarith [sq_abs d, mul_le_mul_of_nonneg_right H.displacement (abs_nonneg d)]
  have h₂ : |(exp (-2*d) - 1 - -2*d)*C| ≤ 4*e*|d| * 3 := by
    rw [abs_mul]
    exact mul_le_mul h₁ hc (abs_nonneg _) (by have := H.nonneg; positivity)
  have h₃ : |2*d*(C-2)| ≤ 2*|d| * e := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
    exact H.expansion
  have h₄ : |exp (-2*d)*C*A*Q| ≤ 2*3*e*|Q| := by
    simp only [abs_mul]
    have := (short_exp hx).1
    have := H.shift
    gcongr
  have he : exp (-2*d)*((1+A*Q)*C) - C + 4*d =
      (exp (-2*d) - 1 - -2*d)*C - 2*d*(C-2) + exp (-2*d)*C*A*Q := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) h₄).trans
  linarith

theorem factor : |exp (-2*d-2*φ)| ≤ 2 ∧ |(1+A*Q)^2 - exp (-2*d-2*φ)| ≤ 11*e := by
  have hx : |-2*d-2*φ| ≤ 4*e := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [H.displacement,H.conformal]
  obtain ⟨h₁,h₂⟩ := short_exp (hx.trans (by linarith [H.limit]))
  have h₃ : |2+A*Q| ≤ 3 := by
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [H.lapse_error,H.limit]
  have h₄ : |(1+A*Q)^2-1| ≤ 3*e := by
    rw [show (1+A*Q)^2-1 = (2+A*Q)*(A*Q) by ring, abs_mul]
    exact mul_le_mul h₃ H.lapse_error (abs_nonneg _) (by norm_num)
  refine ⟨h₁, ?_⟩
  rw [show (1+A*Q)^2 - exp (-2*d-2*φ) =
    ((1+A*Q)^2-1) - (exp (-2*d-2*φ)-1) by ring]
  apply (abs_sub _ _).trans
  linarith

end Small
end Vacuum.Fixed.Meridian
