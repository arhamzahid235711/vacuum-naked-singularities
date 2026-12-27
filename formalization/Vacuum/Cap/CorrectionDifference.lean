module

public import Vacuum.Cap.GapSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual correction and cubic differences. In particular the square of
the correction costs |s|^(-5/6), which is locally integrable. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex
open scoped ComplexConjugate

private theorem product_gap (a b c d : ℂ) :
    normSq (a*b-c*d) ≤ 2*normSq (a-c)*normSq b + 2*normSq c*normSq (b-d) := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  simpa only [normSq_mul,mul_assoc] using norm_add ((a-c)*b) (c*(b-d))

private theorem cubic_gap (a b c d : ℂ) :
    normSq (↑(normSq a)*b-↑(normSq c)*d) ≤
      4*(normSq (a-c)*normSq a*normSq b + normSq c*normSq (a-c)*normSq b +
        normSq c*normSq c*normSq (b-d)) := by
  rw [← mul_conj,← mul_conj,
    show a*conj a*b-c*conj c*d =
      (a-c)*conj a*b + c*conj (a-c)*b - c*conj c*(d-b) by
        rw [map_sub]
        ring]
  have hn : normSq (d-b) = normSq (b-d) := by rw [← neg_sub b d,normSq_neg]
  simpa only [normSq_mul,normSq_conj,hn] using
    norm_three ((a-c)*conj a*b) (c*conj (a-c)*b) (c*conj c*(d-b))

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {U : Polar} {A s ε : ℝ}

theorem correction_bound (h : Shape M E x s ε) (g : Shape N F x s ε)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) :
    normSq (correction M E x - correction N F x) ≤ 4*ε^2*A*weak s := by
  have h₁ := mul_le_mul (dCbar d) h.incoming (normSq_nonneg _) d.nonneg
  have h₂ := mul_le_mul g.outgoing (dBm d) (normSq_nonneg _) (sq_nonneg _)
  refine (product_gap _ _ _ _).trans ?_
  linarith only [h₁,h₂]

theorem weighted_correction (hs : Band s) (h : Shape M E x s ε) (g : Shape N F x s ε)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) :
    singular s * normSq (correction M E x - correction N F x) ≤
      4*ε^2*A*envelope s := by
  rw [← weak_envelope hs,mul_left_comm (4*ε^2*A)]
  exact mul_le_mul_of_nonneg_left (correction_bound h g d) (zero_le_one.trans hs.strong)

theorem cubic_bound (hs : Band s) (h : Shape M E x s ε) (g : Shape N F x s ε)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) (he : ε^2 ≤ 1) :
    normSq (cubic M E x - cubic N F x) ≤ 36*ε^2*A*envelope s := by
  have ha := d.nonneg
  have hw := weak_nonneg s
  have h₁ := mul_le_mul (mul_le_mul (dBm d) h.incoming (normSq_nonneg _)
    (mul_nonneg ha hw)) h.full (normSq_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul g.incoming (dBm d) (normSq_nonneg _)
    (mul_nonneg (sq_nonneg _) hw)) h.full (normSq_nonneg _) (by positivity)
  have h₃ := mul_le_mul (mul_le_mul g.incoming g.incoming (normSq_nonneg _)
    (mul_nonneg (sq_nonneg _) hw)) (dCm d) (normSq_nonneg _) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he (show 0 ≤ ε^2*A*weak s^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (weak_sq hs) (show 0 ≤ 36*ε^2*A by positivity)
  unfold cubic
  refine (cubic_gap _ _ _ _).trans (le_trans ?_ h₅)
  linarith only [h₁,h₂,h₃,h₄]

end Vacuum.Cap.Comparison
