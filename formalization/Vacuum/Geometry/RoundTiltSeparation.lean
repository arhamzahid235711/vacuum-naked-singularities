module

public import Vacuum.Geometry.RoundTiltIdentity
import Mathlib.Tactic.Ring

/-!
Exact separation of the tilted error in (G10). The nonlinear
reference part depends solely on f and z. The linear part uses
the two subtracted quantities from the earlier transport step.
The physical remainder uses only the metric and tetrad.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

def unshifted (M : Lorentz) (E : Tetrad) (x : Vec) :=
  conj (boostPair M E x) * Bm M E x -
  boostPair M E x * connectionField M E .Bbar x -
  W M E x 1 +
  mD (E-field) x (connectionField M E .Bbar) -
  barMD (E-field) x (Bm M E) -
  2 * ((screenSpin M E x - polarSpin x) * Bm M E x)

def tiltLinear (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  rho x * deltaBoost M E f z x - rho x * (rho x * deltaCoord E f z 0 x)

def tiltNonlinear (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  tiltBoost f z x * tiltGap f x -
  2 * (rho x * (tiltC f z x * tiltGap f x)) +
  (tiltC f z x * tiltGap f x) * tiltGap f x +
  rawA x * (tiltGap f x * tiltGrad f x)

def wholeError (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  ↑(radius x) * (unshifted M E x + tiltLinear M E f z x + tiltNonlinear f z x)

variable {M : Lorentz} {E : Tetrad} {n : ℕ} {x : Vec} {f : Vec → ℝ} {z : Slopes}

theorem delta_source_point (h : OpticalAt M E x) (hx : x ∈ Calc.patch)
    (hp : ∀ i, Horizontal i → E i x 1 = 0) (hs : Steady f z x) :
    deltaSource M E f x = wholeError M E f z x := by
  rw [deltaSource,Pi.add_apply,raw_raise hx.1 (tiltTrace_diff hs.diff hs.positive),
    rawSource,frameError,drift_trace h hx hp,tilt_md hs]
  simp only [codazziLower,codazziW,orientation,ite_true,ofReal_one,shearN_eq,trace_entry h,
    wholeError,unshifted,tiltLinear,tiltNonlinear,deltaBoost,deltaCoord,tiltC,tiltGap,
    Pi.sub_apply,Pi.add_apply]
  ring

theorem delta_source_germ (h : ClassicalAt M E n x) (hs : ∀ᶠ y in 𝓝 x, Steady f z y) :
    deltaSource M E f =ᶠ[𝓝 x] wholeError M E f z := by
  filter_upwards [h.optical.optical_near,Calc.patch_open.eventually_mem h.inside,
    projected h (.inl rfl),projected h (.inr rfl),hs] with y hy hp h₂ h₃ ht
  apply delta_source_point hy hp _ ht
  rintro i (rfl|rfl)
  · exact h₂
  · exact h₃

end Vacuum.Geometry.Spin.Spherical.Round
