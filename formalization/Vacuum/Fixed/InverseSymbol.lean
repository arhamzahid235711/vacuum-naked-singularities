module

public import Vacuum.Fixed.InverseFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reverse transport of slope and Laplace data

The quotient and the transformed Laplacian are fields in the
original coordinate. Their order is proved before composing
with the forward height.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change

def slopeField (d f : ℝ → ℝ) (t : ℝ) := D f t*(d t)⁻¹

def reverseLap {k : ℕ} (a : Axis k) (w : Fields k) (d e c f : ℝ → ℝ) (t : ℝ) :=
  (radialLaplace f t-slopeField d f t * remainder a w (principal d e c) t) *
    reciprocal d e c t

def inverseSlope (r : Relabel) (d f : ℝ → ℝ) (t : ℝ) :=
  2*t*slopeField d f (r.F t)

variable {m k : ℕ} {a : Axis k} {r : Relabel} {d e c f : ℝ → ℝ} {p w : Fields k}

theorem InOrder.cont (h : InOrder m f) : ContinuousOn f heights := h.choose_spec.cont

theorem InOrder.diff (h : InOrder m f) (hm : 5 ≤ m) {t} (ht : t ∈ strip) :
    DifferentiableAt ℝ f t := by
  obtain ⟨_,he⟩ := h
  obtain ⟨_,hx,_⟩ := he.coeff
  exact (hx.derivative hm he.cont he.invariant _ ht).differentiableAt

namespace Reverse
variable (h : Reverse m a r d e c p w)
include h

theorem slope_mem (hm : 4 ≤ m) (hf : Test f) : InOrder m (slopeField d f) :=
  (hf.derivative.mem _).mul h.factors.slope.inv hm

theorem reverse_mem (hm : 4 ≤ m) (hk : m ≤ k) (hf : Test f) :
    InOrder m (reverseLap a w d e c f) :=
  ((hf.lap.mem _).sub ((h.slope_mem hm hf).mul
    (h.direct.remainder_mem hm hk) hm)).mul (h.factors.reciprocal_mem hm) hm

theorem inverse_cont (hm : 4 ≤ m) (hf : Test f) :
    ContinuousOn (inverseSlope r d f) heights :=
  (continuousOn_id.const_mul _).mul ((h.slope_mem hm hf).cont.comp h.regular.cont h.regular.maps)

theorem inverse_derivative (hf : Test f) (t) (ht : t ∈ strip) :
    HasDerivAt (f ∘ r.F) (inverseSlope r d f t) t := by
  have he : inverseSlope r d f t = deriv f (r.F t)*r.j t := by
    rw [inverseSlope,slopeField,← hf.identity]
    linear_combination -2*D f (r.F t) * h.ratio t ht
  rw [he]
  exact (smooth_d hf.smooth _).comp t (h.regular.derivative _ ht)

theorem lift_derivative (hf : Test f) (t) (ht : t ∈ strip) :
    (slopeField d f ∘ r.F) (a.F t) * p a t = deriv f t := by
  have hw := Ioo_subset_Icc_self ht
  have hd : 0 < d t := lt_of_lt_of_le (by norm_num) (h.factors.slope.bounds _ hw).1
  rw [Function.comp_apply,h.other hw,h.p_reg _ ht,slopeField,← hf.identity]
  field_simp

end Reverse
end Vacuum.Fixed.Zonal.Change
