module

public import Vacuum.Fixed.Seed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonzero degree two of the specified seed

The sign corresponds to positive area dt ∧ da and t = −cos θ.
Only the nonnegativity of the cutoff and its value at the equator
are used for strictness.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal
open Meridian

theorem slope_two (t : ℝ) : slope 2 t = 6*t := by
  rw [show 2 = 1+1 from rfl,raised_slope]
  norm_num [wave,slope,leg]
  ring

theorem coexact_first (t : ℝ) :
    coexact 0 t = -(root 0)⁻¹ * ((size 2)⁻¹ * (6*t)) := by
  rw [coexact,show degree 0 = 2 from rfl,slope_two]

namespace Cutoff
variable {a : ℝ → ℝ} (h : Cutoff a)
include h

theorem quadrupole_integral :
    0 < ∫ t in (-1:ℝ)..1, R t * (t*beta a t) := by
  have hR := radius_cont
  have hb := h.beta_smooth.continuous
  apply intervalIntegral.integral_pos (by norm_num) (by fun_prop)
  · intro t ht
    have hm : t ∈ heights := ⟨ht.1.le,ht.2⟩
    exact mul_nonneg (radius_nonneg (abs_le.mpr hm)) (h.signed_height _ hm)
  refine ⟨1/2,by norm_num,?_⟩
  exact mul_pos (radius_pos (by norm_num [strip]))
    (mul_pos (by norm_num) (h.beta_pos _ (by norm_num) (by norm_num)))

theorem quadrupole : moment (seed a).A 2 < 0 := by
  have ht := smooth_regular h.beta_smooth
  have he : moment (seed a).A 2 = root 0 * vectorMoment (beta a) 0 := ht.hodge 0
  rw [he,vectorMoment,vectorPair,pair]
  apply mul_neg_of_pos_of_neg (root_pos 0)
  apply mul_neg_of_pos_of_neg area_pos
  have hf : (fun t => beta a t * (R t * coexact 0 t)) =
      fun t => -((root 0)⁻¹ * (size 2)⁻¹ * 6) * (R t * (t*beta a t)) := by
    funext t; rw [coexact_first]; ring
  rw [hf,intervalIntegral.integral_const_mul]
  have hs := size_pos 2
  have hr := root_pos 0
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) h.quadrupole_integral

theorem negative_entry {k : ℕ} {v : Coeff} (hv : Target k v (seed a)) : v 0 < 0 := by
  have he := hv.curl.coordinate 1
  change v 0 = _ at he
  rw [he]
  exact mul_neg_of_pos_of_neg (pow_pos (freq_pos _) _) h.quadrupole

theorem nonzero {k : ℕ} {v : Coeff} (hv : Target k v (seed a)) : v ≠ 0 := by
  intro he
  have hh := h.negative_entry hv
  rw [he] at hh
  exact lt_irrefl _ hh

end Cutoff
end Vacuum.Fixed.Zonal
