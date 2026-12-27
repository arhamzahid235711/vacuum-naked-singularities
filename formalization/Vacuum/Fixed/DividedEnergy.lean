module

public import Vacuum.Fixed.DividedJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Hardy inequalities in height

The apparent singularities cost two round Sobolev orders. The
boundary terms have the needed sign at both endpoints, including
for the equatorial quotient whose primitive need not vanish.
-/

@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change
open Meridian

variable {p q P f : ℝ → ℝ}

theorem pair_flux (hp : ContinuousOn p heights) (hq : ContinuousOn q heights)
    (hP : ContDiff ℝ ∞ P) (hb : P 1 ≤ P (-1))
    (h : ∀ t ∈ heights, p t^2 ≤ 4*q t^2 + deriv P t) : pair p p ≤ 4*pair q q := by
  have hd := (smooth_deriv hP).continuous.continuousOn (s := heights)
  have hm := intervalIntegral.integral_mono_on ordered
    (int_of_cont (hp.fun_mul hp)) (int_of_cont (((hq.fun_mul hq).const_mul 4).fun_add hd))
    (by intro t ht; simpa only [sq] using h t ht)
  rw [intervalIntegral.integral_add (int_of_cont ((hq.fun_mul hq).const_mul 4))
    (int_of_cont hd),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => smooth_d hP t)
      (int_of_cont hd)] at hm
  unfold pair
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (hm.trans (add_le_of_nonpos_right (sub_nonpos.mpr hb)))
    area_pos.le

theorem radius_nonneg {t : ℝ} (ht : t ∈ heights) : 0 ≤ R t := by
  unfold R
  nlinarith [ht.1,ht.2]

namespace Test
variable (h : Test f)
include h

theorem equator_energy : pair (equator f) (equator f) ≤ 4*pair (D f) (D f) := by
  have hp := h.equator_test.smooth
  apply pair_flux hp.continuous.continuousOn h.derivative.smooth.continuous.continuousOn
    (P := fun t => -(t*equator f t^2)) (by fun_prop)
  · nlinarith [sq_nonneg (equator f 1),sq_nonneg (equator f (-1))]
  intro t _
  rw [((hasDerivAt_id' t).fun_mul ((smooth_d hp t).fun_pow 2)).fun_neg.deriv,h.equator_jet]
  norm_num
  nlinarith only [sq_nonneg (equator f t+t*deriv (equator f) t),sq_nonneg (equator f t)]

theorem pole_energy : pair (pole f) (pole f) ≤ 4*pair (D f) (D f) := by
  have hp := h.pole_test.smooth
  apply pair_flux hp.continuous.continuousOn h.derivative.smooth.continuous.continuousOn
    (P := fun t => t*R t*pole f t^2) (by unfold R; fun_prop)
  · norm_num [R]
  intro t ht
  rw [(((hasDerivAt_id' t).fun_mul (radius_deriv t)).fun_mul ((smooth_d hp t).fun_pow 2)).deriv]
  norm_num
  have he := congrArg (fun x => 2*t*pole f t*x) (h.pole_jet t)
  have hi := mul_nonneg (radius_nonneg ht) (sq_nonneg (D f t))
  unfold R at *
  nlinarith only [he,hi,sq_nonneg (t*(pole f t-2*D f t))]

theorem D_energy : pair (D f) (D f) ≤ 4*pair (radialLaplace f) (radialLaplace f) := by
  have hq := h.derivative.smooth
  apply pair_flux hq.continuous.continuousOn (smooth_laplace h.smooth).2.lap
    (P := fun t => -(2*(t*R t*(1-3*t^2)*D f t^2))) (by unfold R; fun_prop)
  · norm_num [R]
  intro t ht
  have hh : HasDerivAt (fun t : ℝ => 1-3*t^2) (-6*t) t := by
    convert (((hasDerivAt_id' t).fun_pow 2).const_mul 3).const_sub 1 using 1
    norm_num
    ring
  rw [((((((hasDerivAt_id' t).fun_mul (radius_deriv t)).fun_mul hh).fun_mul
    ((smooth_d hq t).fun_pow 2)).const_mul 2).fun_neg).deriv]
  norm_num
  have he := congrArg (fun x => 2*(1-3*t^2)*D f t*x) (h.lap_id t)
  have hi : 0 ≤ 4-(1-3*t^2)^2 := by
    have hs := radius_nonneg ht
    unfold R at hs
    nlinarith [mul_nonneg hs (show 0 ≤ 1+3*t^2 by positivity)]
  have ha := mul_nonneg hi (sq_nonneg (radialLaplace f t))
  unfold R at *
  nlinarith only [he,ha,sq_nonneg (D f t-(1-3*t^2)*radialLaplace f t),
    sq_nonneg (t^2*D f t)]

end Test
end Vacuum.Fixed.Zonal.Change
