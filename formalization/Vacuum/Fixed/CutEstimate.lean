module

public import Vacuum.Fixed.CutBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of the differentiated terms of (10)

We keep the full Lipschitz estimate in the size e and then specialize
it to the fixed-point equation with a numerical smallness margin.
-/

@[expose] public section
noncomputable section
open Real
namespace Vacuum.Fixed.Meridian

namespace Small
variable {e C φ D κ d Q A U T : ℝ}
variable (H : Small e C φ D κ d Q A U T)
include H

private theorem lower_terms :
    |2*U*Q^2/(1+A*Q)^2 - 4*T*Q - (D+4*κ)*Q^2/(1+A*Q)| ≤ 22*e*|Q| := by
  have he := H.nonneg
  have hh := H.lapse_bounds.1
  have hp : 0 < 1+A*Q := by linarith
  have hq : |Q|^2 ≤ |Q| := by nlinarith [H.gradient,H.limit,abs_nonneg Q]
  have hn : |D+4*κ| ≤ 5*e := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith [H.divergence,H.exponent]
  have h₁ : |2*U*Q^2/(1+A*Q)^2| ≤ 8*e*|Q| := by
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hp,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := H.deformation
    calc
      _ ≤ 2*e*|Q| / (1/2:ℝ)^2 := by gcongr
      _ = _ := by ring
  have h₂ : |4*T*Q| ≤ 4*e*|Q| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := H.torsion
    gcongr
  have h₃ : |(D+4*κ)*Q^2/(1+A*Q)| ≤ 10*e*|Q| := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hp]
    calc
      _ ≤ 5*e*|Q| / (1/2:ℝ) := by gcongr
      _ = _ := by ring
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) h₃).trans
  linarith

private theorem derivative_terms (W : ℝ) :
    |exp (-2*d-2*φ) * (-2*(W-U*Q^2)/(1+A*Q)^2 - 4*T*Q -
      (D+4*κ)*Q^2/(1+A*Q)) + 2*W| ≤ 88*e*|W| + 44*e*|Q| := by
  let h := 1+A*Q
  let G := exp (-2*d-2*φ)
  obtain ⟨hG,hm⟩ := H.factor
  have he := H.nonneg
  have hh : 1/2 ≤ h := H.lapse_bounds.1
  have hp : 0 < h := by linarith
  have hw : |2*(h^2-G)*W/h^2| ≤ 88*e*|W| := by
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hp,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    change |h^2-G| ≤ 11*e at hm
    calc
      _ ≤ 2*(11*e)*|W| / (1/2:ℝ)^2 := by gcongr
      _ = _ := by ring
  have hl : |G*(2*U*Q^2/h^2 - 4*T*Q - (D+4*κ)*Q^2/h)| ≤ 44*e*|Q| := by
    rw [abs_mul]
    refine (mul_le_mul hG H.lower_terms (abs_nonneg _) (by norm_num)).trans ?_
    exact le_of_eq (by ring)
  have hsplit : G * (-2*(W-U*Q^2)/h^2 - 4*T*Q - (D+4*κ)*Q^2/h) + 2*W =
      2*(h^2-G)*W/h^2 + G*(2*U*Q^2/h^2 - 4*T*Q - (D+4*κ)*Q^2/h) := by
    field_simp
    ring
  change |G * (-2*(W-U*Q^2)/h^2 - 4*T*Q - (D+4*κ)*Q^2/h) + 2*W| ≤ _
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hw hl)

/-- A pointwise form of (11), uniform in the height variable. -/
theorem estimate (W : ℝ) :
    |returned C φ D κ d Q A U T W - C + 2*(W+2*d)| ≤
      88*e*(|W| + |Q| + |d|) := by
  have he := H.nonneg
  let G := -2*(W-U*Q^2)/(1+A*Q)^2 - 4*T*Q - (D+4*κ)*Q^2/(1+A*Q)
  have hsplit : returned C φ D κ d Q A U T W - C + 2*(W+2*d) =
      (exp (-2*d)*((1+A*Q)*C) - C + 4*d) + (exp (-2*d-2*φ)*G + 2*W) := by
    rw [show -2*d-2*φ = -2*d + -2*φ by ring, exp_add]
    unfold returned G
    ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  apply (add_le_add H.scalar_remainder (H.derivative_terms W)).trans
  nlinarith [abs_nonneg d, abs_nonneg Q]

theorem fixed_inequality (he : e ≤ 1/256) {W : ℝ}
    (hc : returned C φ D κ d Q A U T W = C) :
    4*(W+2*d)^2 ≤ d^2 + Q^2 + W^2 := by
  have h := H.estimate W
  rw [hc, sub_self, zero_add] at h
  have h₁ : |2*(W+2*d)| ≤ 1/2*(|W| + |Q| + |d|) :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  nlinarith [sq_abs (2*(W+2*d)), sq_abs W, sq_abs Q, sq_abs d,
    sq_nonneg (|W|-|d|), sq_nonneg (|W|-|Q|), sq_nonneg (|d|-|Q|)]

end Small

/-- All meridional coefficients of the smallness condition. -/
def Data.small (g : Data) (e t d p : ℝ) : Prop :=
  Small e g.C g.φ (g.D t) g.κ d (√(R t)*p)
    (√(R t)*g.a) (R t*g.a₁) (√(R t)*g.y)

theorem Data.positive_lapse {g : Data} {e t d p : ℝ} (ht : |t| ≤ 1)
    (h : g.small e t d p) : 0 < g.h t p := by
  have h₁ := (show Small _ _ _ _ _ _ _ _ _ _ from h).lapse_bounds.1
  rw [mul_mul_mul_comm (√(R t)), Real.mul_self_sqrt (radius_nonneg ht), ← mul_assoc] at h₁
  exact lt_of_lt_of_le (by norm_num) h₁

theorem Data.fixed_inequality {g : Data} {e t d p p₁ : ℝ} (ht : |t| ≤ 1)
    (h : g.small e t d p) (he : e ≤ 1/256) (hc : g.changed t d p p₁ = g.C) :
    4*(lap t p p₁+2*d)^2 ≤ d^2 + R t*p^2 + (lap t p p₁)^2 := by
  rw [changed_returned _ _ _ _ _ ht (g.positive_lapse ht h).ne'] at hc
  unfold Data.small at h
  have h₁ := h.fixed_inequality he hc
  rwa [mul_pow (√(R t)), Real.sq_sqrt (radius_nonneg ht)] at h₁

end Vacuum.Fixed.Meridian
