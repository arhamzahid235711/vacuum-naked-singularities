module

public import Vacuum.Fixed.Divided
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivative identities at the poles and equator
-/

@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change
open Meridian

variable {f g : ℝ → ℝ}

theorem divided_sub (h : ContDiff ℝ ∞ f) (j : ContDiff ℝ ∞ g) (b : ℝ) :
    divided b (fun t => f t-g t) = fun t => divided b f t-divided b g t := by
  refine eq_off (b := b) (divided_smooth b (h.sub j)).continuous
    ((divided_smooth b h).continuous.sub (divided_smooth b j).continuous) ?_
  intro t ht
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  rw [divided_id (h.sub j),mul_sub,divided_id h,divided_id j]
  ring

namespace Test
variable (h : Test f)
include h

theorem D_sub (j : Test g) :
    D (fun t => f t-g t) = fun t => D f t-D g t := by
  refine eq_off (b := 0) (h.sub j).derivative.smooth.continuous
    (h.derivative.smooth.continuous.sub j.derivative.smooth.continuous) ?_
  intro t ht
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ht)
  rw [(h.sub j).identity,mul_sub,h.identity,j.identity,
    ((smooth_d h.smooth t).fun_sub (smooth_d j.smooth t)).deriv]

theorem equator_sub (j : Test g) :
    equator (fun t => f t-g t) = fun t => equator f t-equator g t := by
  rw [equator,divided_sub h.smooth j.smooth,
    divided_sub (divided_smooth 0 h.smooth) (divided_smooth 0 j.smooth)]
  rfl

theorem pole_sub (j : Test g) :
    pole (fun t => f t-g t) = fun t => pole f t-pole g t := by
  rw [pole,divided_sub h.smooth j.smooth,
    divided_sub (divided_smooth 1 h.smooth) (divided_smooth 1 j.smooth)]
  rfl

theorem lap_id (t : ℝ) : radialLaplace f t =
    2*((1-3*t^2)*D f t+t*R t*deriv (D f) t) := by
  have he := ((radius_deriv t).fun_mul
    (((hasDerivAt_id' t).const_mul 2).fun_mul (smooth_d h.derivative.smooth t))).deriv
  simp_rw [h.identity] at he
  unfold radialLaplace
  rw [he,← h.identity t]
  unfold R
  ring

theorem equator_jet (t : ℝ) :
    D f t = equator f t+t*deriv (equator f) t/2 := by
  have hp := h.equator_test.smooth
  refine congrFun (g := fun t => equator f t+t*deriv (equator f) t/2)
    (eq_off (b := 0) h.derivative.smooth.continuous
      (hp.continuous.add ((continuous_id.mul (smooth_deriv hp).continuous).div_const _)) ?_) t
  intro s hs
  have he := ((hasDerivAt_id' s).fun_pow 2 |>.fun_mul (smooth_d hp s)).deriv
  simp_rw [h.equator_id,((smooth_d h.smooth s).sub_const (f 0)).deriv] at he
  norm_num at he
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs)
  rw [h.identity,he]
  ring

theorem pole_jet (t : ℝ) :
    2*t*D f t = 2*t*pole f t-R t*deriv (pole f) t := by
  have he := ((radius_deriv t).fun_mul (smooth_d h.pole_test.smooth t)).deriv
  simp_rw [h.pole_id,((smooth_d h.smooth t).const_sub (f 1)).deriv] at he
  rw [h.identity]
  linarith

end Test
end Vacuum.Fixed.Zonal.Change
