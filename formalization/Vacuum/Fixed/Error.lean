module

public import Vacuum.Fixed.Parseval
public import Vacuum.Fixed.Detection
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The geometric remainder as a genuine L² error

Integrate the pointwise estimate of the changed expansion against
round area. The signed cross term is fixed by integration by parts.
The displaced cut need not be a fixed point for this estimate.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Vacuum.Fixed
namespace Meridian.Small

theorem squared {e C φ D κ d Q A U T : ℝ}
    (h : Small e C φ D κ d Q A U T) (W : ℝ) :
    (returned C φ D κ d Q A U T W - C + 2*(W+2*d))^2 ≤
      (176*e)^2 * (d*d + 2*(Q^2) + W*W) := by
  have he := h.nonneg
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (h.estimate W) 2
  rw [sq_abs,mul_pow] at h₁
  have h₂ : (|W| + |Q| + |d|)^2 ≤ 4*(d*d + 2*(Q^2) + W*W) := by
    nlinarith [sq_abs W,sq_abs Q,sq_abs d,sq_nonneg (|W|-|Q|),
      sq_nonneg (|W|-|d|),sq_nonneg (|Q|-|d|)]
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring))

end Meridian.Small

namespace Zonal
open Meridian

variable {d p w E : ℝ → ℝ}

def density (d p w : ℝ → ℝ) (t : ℝ) :=
  d t*d t + 2*(p t * (R t*p t)) + w t*w t

theorem Laplace.cont_density (h : Laplace d p w) : ContinuousOn (density d p w) heights :=
  ((h.val.mul h.val).add
    (continuousOn_const.mul (h.slope.mul (radius_cont.mul h.slope)))).add
    (h.lap.mul h.lap)

theorem Laplace.integral_density (h : Laplace d p w) :
    2*π * (∫ t in (-1:ℝ)..1, density d p w t) =
      pair (fun t => d t-w t) (fun t => d t-w t) := by
  have hd : ContinuousOn (fun t => d t*d t) heights := h.val.mul h.val
  have hp : ContinuousOn (fun t => 2*(p t*(R t*p t))) heights :=
    continuousOn_const.mul (h.slope.mul (radius_cont.mul h.slope))
  have hw : ContinuousOn (fun t => w t*w t) heights := h.lap.mul h.lap
  have ha : ContinuousOn (fun t => d t*d t + 2*(p t*(R t*p t))) heights := hd.add hp
  rw [diag_sub h.val h.lap,h.energy]
  unfold density pair
  rw [intervalIntegral.integral_add (int_of_cont ha) (int_of_cont hw),
    intervalIntegral.integral_add (int_of_cont hd) (int_of_cont hp),
    intervalIntegral.integral_const_mul]
  ring

theorem Laplace.integral_bound (h : Laplace d p w) (hE : ContinuousOn E heights)
    {a : ℝ} (he : ∀ t ∈ strip, E t ^ 2 ≤ a^2 * density d p w t) :
    pair E E ≤ a^2 * pair (fun t => d t-w t) (fun t => d t-w t) := by
  rw [← h.integral_density]
  have hm : (∫ t in (-1:ℝ)..1, E t*E t) ≤ ∫ t in (-1:ℝ)..1, a^2 * density d p w t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ordered
      (int_of_cont (hE.mul hE)) (int_of_cont (continuousOn_const.mul h.cont_density))
    intro t ht
    rw [← sq]
    exact he t ht
  rw [intervalIntegral.integral_const_mul] at hm
  exact (mul_le_mul_of_nonneg_left hm area_pos.le).trans_eq (by ring)

end Zonal
end Vacuum.Fixed
