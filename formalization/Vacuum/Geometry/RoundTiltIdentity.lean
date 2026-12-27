module

public import Vacuum.Geometry.RoundDriftSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Separating the tilted terms from the physical Codazzi residual.
The two possibly linear terms are precisely the boost and drift
differences. The rest involves the small tilted comparison twice.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {n : ℕ} {x : Vec} {f : Vec → ℝ} {z : Slopes}

def tiltGap (f : Vec → ℝ) := tiltTrace f + rho

def tiltC (f : Vec → ℝ) (z : Slopes) := screenCoord (tiltScreen f z) 0

def tiltGrad (f : Vec → ℝ) (x : Vec) :=
  du 2 (tiltTrace f) x + I * du 3 (tiltTrace f) x

theorem rho_derivative (hx : x ∈ region) (a : Vec) :
    D a rho x = rho x ^ 2 * (↑(a 0) - ↑(a 1)) := by
  have h := d_tiltTrace (polar_steady hx).diff (polar_steady hx).positive a
  have hs : shifted 0 = radius := by ext; simp [shifted]
  have he : D a (fun y => -rho y) x = -D a rho x := by simp [D]
  rw [polar_tilt,he,hs,D_radius] at h
  push_cast at h
  have ht := ofReal_ne_zero.mpr (radius_pos hx).ne'
  have hr : rho x = (↑(radius x) : ℂ)⁻¹ := by simp [rho,polar]
  rw [hr] at h ⊢
  field_simp at h ⊢
  linear_combination -h

theorem drift_trace (h : OpticalAt M E x) (hx : x ∈ Calc.patch)
    (hp : ∀ i, Horizontal i → E i x 1 = 0) :
    mD (E-field) x (shapeScalar M E 0) =
      mD (E-field) x (connectionField M E .Bbar) - screenCoord E 0 x * rho x ^ 2 := by
  have hh (i : Slot) (hi : Horizontal i) : D ((E-field) i x) (shapeScalar M E 0) x =
      D ((E-field) i x) (connectionField M E .Bbar) x - ↑(E i x 0) * rho x ^ 2 := by
    have he : connectionField M E .Bbar =ᶠ[𝓝 x] fun y => shapeScalar M E 0 y + rho y :=
      h.optical_near.mono fun _ hy => (eq_add_of_sub_eq (trace_entry hy).symm)
    have hr := (rho_coeff x hx).differentiableAt (by simp)
    have hv := hp i hi
    rw [D_congr he,D_add _ (h.scalar_diff 0) hr,rho_derivative hx.1]
    rcases hi with rfl|rfl <;> simp [field,hv] <;> ring
  rw [mD,mD,hh 2 (.inl rfl),hh 3 (.inr rfl)]
  have hc : screenCoord E 0 x = ↑(E 2 x 0) + I * ↑(E 3 x 0) := by
    apply Complex.ext <;> simp [screenCoord]
  rw [hc]
  ring

theorem speed_tilt (f : Vec → ℝ) (x : Vec) :
    (speed x : ℂ) = ↑(tiltSpeed f x) + rawA x * tiltGap f x := by
  simp [speed,tiltSpeed,tiltGap,tiltTrace,rho,polar,rawA]
  simp only [div_eq_mul_inv]
  ring

theorem tilt_md (h : Steady f z x) :
    mD field x (tiltTrace f) =
      tiltBoost f z x * tiltTrace f x + rawA x * (tiltGap f x * tiltGrad f x)
        + tiltC f z x * tiltTrace f x ^ 2 := by
  have ht := tilt_reference z h.diff h.fixed.self_of_nhds h.positive
  have hc : tiltC f z x = ↑(tiltDrift f z 2 x) + I * ↑(tiltDrift f z 3 x) := by
    apply Complex.ext <;> simp [tiltC,screenCoord,tiltScreen]
  have hd (i : Slot) :
      D (tiltScreen f z i x) (tiltTrace f) x =
      ↑(tiltSpeed f x) * D (axis i) (tiltTrace f) x -
        ↑(tiltDrift f z i x) * (tiltTrace f x)^2 := by
    rw [← neg_mul_neg (↑(tiltDrift f z i x) : ℂ),← h.N_trace]
    simp [tiltScreen,D,map_add,map_smul,Complex.real_smul]
  have he : mD field x (tiltTrace f) = ↑(speed x) * tiltGrad f x := by
    simp [mD,field,tiltGrad,du,conormal,D,map_smul,Complex.real_smul]
    ring
  rw [he,speed_tilt,← ht,hc,mD,hd,hd]
  simp [tiltGrad,du,conormal]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
