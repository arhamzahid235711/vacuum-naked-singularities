module

public import Vacuum.Geometry.FrameLaws
import Mathlib.Tactic.Ring

/-! Smooth polar coefficients and estimates on the tilted frame deviations. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Calc Complex Filter Set
open scoped Topology ComplexConjugate ContDiff

theorem Calc.Levels.cnj {Q : Type*} {loc : Q → Vec} {n : ℕ} {f : Q → Scalar}
    {a b : Q → ℝ} (h : Levels loc n f a b) :
    Levels loc n (fun q x => conj (f q x)) a b := ⟨h.top.cnj,h.low.cnj⟩

namespace Round

def horizontalUnit (j : Slot) : ℂ := ⟨axis 2 j,axis 3 j⟩

theorem spinNumerator_coeff : Calc.coeff spinNumerator := by
  have he : spinNumerator = rawC (-1) 1 := by
    funext x
    apply Complex.ext <;> simp [spinNumerator,rawC]
  rw [he]
  exact fun x _ => (raw_coeff _ _ x ∞).2.2

theorem polarSpin_coeff : Calc.coeff polarSpin := by
  rw [show polarSpin = _ from funext spin_polar]
  exact rho_coeff.mul spinNumerator_coeff

theorem polar_coord (j : Slot) (x : Vec) :
    screenCoord field j x = horizontalUnit j * (rawA x * rho x) := by
  apply Complex.ext <;> simp only [screenCoord,field,horizontalUnit,speed,rawA,rho,polar,
    mul_re,mul_im,ofReal_re,ofReal_im] <;> simp <;> split_ifs <;> ring_nf

theorem polar_coord_coeff (j : Slot) : Calc.coeff (screenCoord field j) := by
  rw [show screenCoord field j = _ from funext (polar_coord j)]
  exact (Calc.coeff.constant _).mul (rawA_coeff.mul rho_coeff)

theorem tilt_screen_eq (f : Vec → ℝ) (z : Slopes) (j : Slot) (x : Vec) :
    screenCoord (tiltScreen f z) j x = ↑(axis 0 j) * tiltC f z x -
      horizontalUnit j * (rawA x * tiltTrace f x) := by
  apply Complex.ext <;> simp only [screenCoord,tiltScreen,horizontalUnit,tiltC,tiltTrace,
    tiltSpeed,rawA,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im] <;> simp <;> split_ifs <;> ring_nf

theorem coord_model_eq (f : Vec → ℝ) (z : Slopes) (j : Slot) (x : Vec) :
    coordModel f z j x = ↑(axis 0 j) * tiltC f z x -
      horizontalUnit j * (rawA x * tiltGap f x) := by
  rw [coordModel,Pi.sub_apply,tilt_screen_eq,polar_coord,tiltGap,Pi.add_apply]
  ring

theorem spin_model_eq (f : Vec → ℝ) (z : Slopes) (x : Vec) :
    spinModel f z x = tiltTrace f x * conj (slope z x) - spinNumerator x * tiltGap f x := by
  rw [spinModel,Pi.sub_apply,tiltSpin,spin_polar,tiltGap,Pi.add_apply]
  ring

namespace TiltSample

variable {K : Set Vec}

theorem coord_model (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (j : Slot) :
    Fit (fun s : TiltSample n K => coordModel s.f s.z j) :=
  (((c_fit n hc hk).scale ↑(axis 0 j)).sub
    (((gap n hc hk).smooth rawA_coeff hc hk mem).scale (horizontalUnit j))).eq
      fun _ _ => (coord_model_eq ..).symm

theorem spin_model (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Fit (fun s : TiltSample n K => spinModel s.f s.z) :=
  ((trace_times (slope_fit n K).cnj hc hk).sub
    ((gap n hc hk).smooth spinNumerator_coeff hc hk mem)).eq fun _ _ => (spin_model_eq ..).symm

end TiltSample
end Round
end Vacuum.Geometry.Spin.Spherical
