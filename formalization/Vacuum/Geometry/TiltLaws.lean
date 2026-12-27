module

public import Vacuum.Geometry.TiltFactors
import Mathlib.Tactic.Ring

/-!
Three exact regular transport equations after subtraction of
the tilted reference. The trace force contains no curvature
and the boost force sees just W₁. There is no residual linear
multiple of the quantity on the left.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

def tracePhysical (M : Lorentz) (E : Tetrad) (x : Vec) :=
  connectionField M E .Bbar x * connectionField M E .Bbar x +
    Bm M E x * conj (Bm M E x)

def boostPhysical (M : Lorentz) (E : Tetrad) (x : Vec) :=
  W M E x 1 -
    (connectionField M E .Bbar x * boostPair M E x + Bm M E x * conj (boostPair M E x))

def driftPhysical (M : Lorentz) (E : Tetrad) (x : Vec) :=
  connectionField M E .Bbar x * screenCoord E 0 x + Bm M E x * conj (screenCoord E 0 x)

def traceForce (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (x : Vec) :=
  tiltGap f x * tiltGap f x - tracePhysical M E x

def boostForce (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  boostPhysical M E x + tiltGap f x * tiltBoost f z x

def driftForce (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  tiltGap f x * tiltC f z x - driftPhysical M E x - deltaBoost M E f z x

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes} {x : Vec} {n : ℕ}

theorem trace_law (h : OpticalAt M E x) (hv : M.IsVacuum) (hu : E 0 x = axis 0)
    (hx : x ∈ Calc.patch) (hs : Steady f z x) :
    normal (fun y => radialTwo y * deltaTrace M E f y) x =
      radialTwo x * traceForce M E f x := by
  rw [radial_twice hx (trace_diff h hs),normal,N_delta_trace h hv hu hs,trace_gap h,
    traceForce,tracePhysical,tiltGap,Pi.add_apply]
  ring

theorem boost_law (h : OpticalAt M E x) (hv : M.IsVacuum) (hu : E 0 x = axis 0)
    (hx : x ∈ Calc.patch) (hs : Steady f z x) :
    normal (fun y => radialOne y * deltaBoost M E f z y) x =
      radialOne x * boostForce M E f z x := by
  rw [radial_once hx (boost_diff h hs),normal,N_delta_boost h hv hu hs,trace_gap h,
    trace_entry h,boostForce,boostPhysical,deltaBoost,Pi.sub_apply]
  ring

theorem drift_law (h : OpticalAt M E x) (hu : E 0 =ᶠ[𝓝 x] fun _ => axis 0)
    (hx : x ∈ Calc.patch) (hs : Steady f z x) :
    normal (fun y => radialOne y * deltaCoord E f z 0 y) x =
      radialOne x * driftForce M E f z x := by
  rw [radial_once hx (drift_diff h hs 0),normal,N_delta_coord h hu hs,trace_gap h,
    trace_entry h,driftForce,driftPhysical,deltaCoord,Pi.sub_apply,tiltC]
  rw [show axis 0 0 = 1 from rfl,ofReal_one,mul_one]
  ring

theorem trace_germ (h : ClassicalAt M E n x) (hs : ∀ᶠ y in 𝓝 x, Steady f z y) :
    normal (fun y => radialTwo y * deltaTrace M E f y) =ᶠ[𝓝 x]
      fun y => radialTwo y * traceForce M E f y := by
  filter_upwards [h.optical.optical_near,Calc.patch_open.eventually_mem h.inside,
    h.fixed,hs] with y hy hx hu ht
  exact trace_law hy h.vacuum hu hx ht

theorem boost_germ (h : ClassicalAt M E n x) (hs : ∀ᶠ y in 𝓝 x, Steady f z y) :
    normal (fun y => radialOne y * deltaBoost M E f z y) =ᶠ[𝓝 x]
      fun y => radialOne y * boostForce M E f z y := by
  filter_upwards [h.optical.optical_near,Calc.patch_open.eventually_mem h.inside,
    h.fixed,hs] with y hy hx hu ht
  exact boost_law hy h.vacuum hu hx ht

theorem drift_germ (h : ClassicalAt M E n x) (hs : ∀ᶠ y in 𝓝 x, Steady f z y) :
    normal (fun y => radialOne y * deltaCoord E f z 0 y) =ᶠ[𝓝 x]
      fun y => radialOne y * driftForce M E f z y := by
  filter_upwards [h.optical.optical_near,Calc.patch_open.eventually_mem h.inside,
    eventually_eventually_nhds.mpr h.fixed,hs] with y hy hx hu ht
  exact drift_law hy hu hx ht

end Vacuum.Geometry.Spin.Spherical.Round
