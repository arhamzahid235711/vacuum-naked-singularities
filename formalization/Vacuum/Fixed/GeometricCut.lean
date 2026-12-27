module

public import Vacuum.Fixed.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cut remainder in the exact phase space of the fixed point

The theorem uses the changed expansion (10) inside the coordinate
interval. At the poles it uses continuous extensions. The inequality
is proved before imposing equality of the two expansions.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Meridian.Cut
open Zonal

def input (v : Cut) (t : ℝ) := (v.data t).C - 2
def w (v : Cut) (t : ℝ) := lap t (v.p t) (v.p₁ t)

/-- Numerical bounds and geometric normalization at a trial point.
g is the returned expansion minus 2 in the same chart. -/
structure Trial (v : Cut) (g : ℝ → ℝ) (e : ℝ) : Prop where
  regular : v.regular
  even : v.invariant
  second : ContinuousOn v.w heights
  first : ContinuousOn v.input heights
  returned : ContinuousOn g heights
  small : ∀ t ∈ strip, (v.data t).small e t (v.d t) (v.p t)
  formula : ∀ t ∈ strip, g t = v.expansion t - 2

/-- The expansions use the full scalar space with its mean. -/
structure Recorded (v : Cut) (g : ℝ → ℝ) (k : ℕ) (c c' u : Coeff) : Prop where
  old : Represents (k+1) c v.input
  new : Represents (k+1) c' g
  displacement : Represents 2 u v.d

variable {v : Cut} {g : ℝ → ℝ} {e : ℝ} {k : ℕ} {c c' u : Coeff}

theorem Trial.laplacian (h : Trial v g e) : Laplace v.d v.p v.w := by
  refine ⟨h.regular.1,h.regular.2.1,h.second,h.regular.2.2.1,?_⟩
  intro x hx
  convert (radius_deriv x).fun_mul (h.regular.2.2.2 x hx) using 1
  unfold w lap
  ring

theorem Trial.nonneg (h : Trial v g e) : 0 ≤ e := by
  have hh := h.small 0 (by norm_num [strip])
  unfold Data.small at hh
  exact hh.nonneg

theorem Trial.error (h : Trial v g e) (t : ℝ) (ht : t ∈ strip) :
    err v.input g v.d v.w t ^ 2 ≤ (176*e)^2 * density v.d v.p v.w t := by
  have ht' : |t| ≤ 1 := abs_le.mpr (Ioo_subset_Icc_self ht)
  have hs := h.small t ht
  have hh := Data.positive_lapse ht' hs
  unfold Data.small at hs
  have he := hs.squared (v.w t)
  rw [mul_pow (√(R t)),Real.sq_sqrt (radius_nonneg ht')] at he
  unfold err input
  rw [h.formula t ht,sub_sub_sub_cancel_right,expansion,changed_returned _ _ _ _ _ ht' hh.ne']
  unfold density
  rw [show v.p t * (R t * v.p t) = R t * (v.p t)^2 by ring]
  exact he

/-- Equation (11), with constant 176 in the component smallness
parameter and H² normalized by the round operator 1−Δ. -/
theorem Trial.remainder (h : Trial v g e) (a : Recorded v g k c c' u) :
    CutRemainder k c c' u (176*e) :=
  Zonal.remainder h.first h.returned h.laplacian h.even a.displacement a.old a.new
    (mul_nonneg (by norm_num) h.nonneg) h.error

theorem Trial.detect (h : Trial v g e) (a : Recorded v g k c c' u)
    (he : e ≤ 1/256) (hc : c' = c) : u = 0 ∧ ∀ t ∈ heights, v.d t = 0 := by
  have hu := ((h.remainder a).detect (by linarith)).mp hc
  exact ⟨hu,a.displacement.zero h.regular.1 h.even hu⟩

end Vacuum.Fixed.Meridian.Cut
