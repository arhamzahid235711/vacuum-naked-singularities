module

public import Vacuum.Fixed.InverseSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Laplace equation in the reverse angular coordinate

Differentiate a flux identity in the known chart, then substitute
the inverse height. Neither a second derivative of the inverse
nor a derivative of the singular quotient of radii is assumed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal.Change.Reverse
open Meridian

variable {m k : ℕ} {a : Axis k} {r : Relabel} {d e c f : ℝ → ℝ} {p w : Fields k}
variable (h : Reverse m a r d e c p w)
include h

theorem flux_id (hf : Test f) {x z : ℝ} (hx : x ∈ strip)
    (hz : HasDerivAt (slopeField d f ∘ r.F) z (a.F x)) :
    radialLaplace f x = w a x*slopeField d f x +
      2*a.F x*R (a.F x)*principal d e c x*z := by
  have hh := ((h.direct.flux a).second _ hx).fun_mul
    (hz.comp x (a.regular _ hx).hasDerivAt)
  have he : (fun t => R t*deriv f t) =ᶠ[𝓝 x]
      (fun t => R t*p a t*((slopeField d f ∘ r.F) ∘ a.F) t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [Function.comp_apply,← h.lift_derivative hf t ht,mul_assoc,mul_comm (p a t)]
  have hm := (hh.congr_of_eventuallyEq he).deriv
  unfold radialLaplace
  rw [hm,Function.comp_apply,Function.comp_apply,h.other (Ioo_subset_Icc_self hx),
    mul_comm z,← mul_assoc (R x*p a x),h.cross x hx]

theorem inverse_id (hf : Test f) {t z : ℝ} (ht : t ∈ strip)
    (hz : HasDerivAt (slopeField d f ∘ r.F) z t) :
    reverseLap a w d e c f (r.F t) =
      (2-6*t^2)*slopeField d f (r.F t) + 2*t*R t*z := by
  have hx := h.regular.open_maps ht
  have hi := h.inverse (Ioo_subset_Icc_self ht)
  have hs := h.flux_id hf hx (z := z) (by rwa [hi])
  rw [hi] at hs
  have he := h.factors.product _ (Ioo_subset_Icc_self hx)
  rw [reverseLap,hs,remainder,hi]
  linear_combination ((2-6*t^2)*slopeField d f (r.F t)+2*t*R t*z) * he

theorem inverse_laplace (hm : 5 ≤ m) (hk : m ≤ k) (hf : Test f) :
    Laplace (f ∘ r.F) (inverseSlope r d f)
      (reverseLap a w d e c f ∘ r.F) := by
  refine ⟨hf.smooth.continuous.comp_continuousOn h.regular.cont,h.inverse_cont (by omega) hf,
    (h.reverse_mem (by omega) hk hf).cont.comp h.regular.cont h.regular.maps,
    h.inverse_derivative hf,?_⟩
  intro t ht
  have hz := ((h.slope_mem (by omega) hf).diff hm (h.regular.open_maps ht) |>.hasDerivAt).comp
    t (h.regular.derivative t ht)
  rw [Function.comp_apply,h.inverse_id hf ht hz]
  convert (radius_deriv t).fun_mul (((hasDerivAt_id' t).const_mul 2).fun_mul hz) using 1
  · rfl
  dsimp only [R,Function.comp_apply]
  ring

end Vacuum.Fixed.Zonal.Change.Reverse
