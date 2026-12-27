module

public import Vacuum.Geometry.RoundSwitch
public import Vacuum.Geometry.RoundLocalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Transfer of gradient harmonics and the dyad phase along boosts. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex
open scoped ComplexConjugate

variable {z : Point}

def boostField (b : Direction) (z : Point) : Point := ![Y b z,-X b z]

def boostFieldValue (b : Direction) (z : Point) : ℂ :=
  complexCoord (boostField b z) / weight z

theorem invert_harmonic (b : Direction) (h : z ∈ punctured) :
    phase (opposite b) (invert z) / weight (invert z) - (opposite b).z =
      phase b z / weight z - b.z := by
  rw [weight_invert h]
  simp [phase,opposite,invert]
  field_simp [(show 0 < radialSq z from h).ne',(weight_pos z).ne']
  unfold weight radialSq
  ring

theorem invert_boostField (b : Direction) (h : z ∈ punctured) :
    D (boostField b z) invert z = boostField (opposite b) (invert z) := by
  have hp := (show 0 < radialSq z from h).ne'
  funext i
  apply mul_left_cancel₀ hp
  rw [d_invert _ h,d_radialSq]
  fin_cases i <;> simp [boostField,X,Y,phase,weight,opposite,invert] <;>
    field_simp <;> unfold radialSq <;> ring

theorem unit_boostField (b : Direction) (h : z ∈ punctured) :
    D (boostField b z) unit z =
      I * (rate (opposite b) (invert z) - (rate b z : ℂ)) * unit z := by
  apply mul_right_cancel₀ (complexCoord_nonzero h)
  rw [mul_assoc (I * _),unit_eq h]
  have hh := d_unit h (boostField b z)
  rw [eq_sub_of_add_eq hh]
  unfold unit
  field_simp [complexCoord_nonzero h]
  apply Complex.ext <;>
    simp [complexCoord_eq,rate,opposite,boostField,X,Y,phase,weight,invert,mul_re,mul_im] <;>
    field_simp [(show 0 < radialSq z from h).ne'] <;> unfold radialSq <;> ring

theorem boostFieldValue_invert (b : Direction) (h : z ∈ punctured) :
    boostFieldValue (opposite b) (invert z) = unit z * boostFieldValue b z := by
  have hw : (weight z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (weight_pos z).ne'
  have hr : (radialSq z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (show 0 < radialSq z from h).ne'
  unfold boostFieldValue unit
  rw [weight_invert h,ofReal_div]
  field_simp [complexCoord_nonzero h]
  apply Complex.ext <;>
    simp [complexCoord_eq,opposite,boostField,X,Y,phase,weight,invert,mul_re,mul_im] <;>
    field_simp [(show 0 < radialSq z from h).ne'] <;> unfold radialSq <;> ring

end Vacuum.Geometry.Spin.Spherical.Round
