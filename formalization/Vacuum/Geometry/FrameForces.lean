module

public import Vacuum.Geometry.FrameRate
import Mathlib.Tactic.NormNum

/-!
Every product in (G2) for the angular frame, the screen connection,
the longitudinal rotation and the longitudinal shift, after polar
and tilted subtraction. The physical part uses curvature indices
one or two. In particular no product of a high angular derivative
of the tilt and a high angular derivative of the metric is needed.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.SourcePoint

open Calc Complex Filter Set
open scoped Topology ComplexConjugate

variable {K : Set Vec} {n : ℕ} {F : Signal n} {a : ℝ}

theorem physical {F : Signal n} (hc : IsCompact K) (hk : K ⊆ Calc.patch)
    (h : StepTerm F) : FrameRate (fun s : SourcePoint n K => F s.site) :=
  here (physical_rate hc hk h)

theorem quadratic {F : Signal n} (hc : IsCompact K) (hk : K ⊆ Calc.patch)
    (h : Quadratic F a) (ha : -(5/6) ≤ a) : FrameRate (fun s : SourcePoint n K => F s.site) :=
  physical hc hk (h.step ha)

theorem model_product {F G : TiltSample n K → Scalar}
    (h : TiltSample.Fit F) (h' : TiltSample.Fit G) :
    FrameRate (fun (s : SourcePoint n K) x => F s.toTiltSample x * G s.toTiltSample x) :=
  here (model_rate (h.nonlinear h').top)

theorem spin_force (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    FrameRate (fun s : SourcePoint n K => spinForce s.M s.E s.f s.z) := by
  have h₁ := (physical hc hk (step_curvature n)).cnj
  have h₂ := quadratic hc hk ((trace_control n).quadratic (spin_control n)) (by norm_num)
  have h₃ := quadratic hc hk ((shear_control n).cnj.quadratic (spin_control n).cnj) (by norm_num)
  have h₄ := model_product (TiltSample.gap n hc hk) (TiltSample.spin_model n hc hk)
  have h₅ := (frame_trace n K).smooth polarSpin_coeff hc hk (fun s => s.mem)
  have h₆ := ((frame_shear n K).smooth polarSpin_coeff hc hk (fun s => s.mem)).cnj
  exact ((((h₁.sub h₂).add h₃).add h₄).sub h₅).add h₆

theorem coord_force (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (j : Slot) :
    FrameRate (fun s : SourcePoint n K => coordForce s.M s.E s.f s.z j) := by
  have h₁ := model_product (TiltSample.gap n hc hk) (TiltSample.coord_model n hc hk j)
  have h₂ := quadratic hc hk ((trace_control n).quadratic (coord_control n j)) (by norm_num)
  have h₃ := quadratic hc hk ((shear_control n).quadratic (coord_control n j).cnj) (by norm_num)
  have h₄ := (frame_trace n K).smooth (polar_coord_coeff j) hc hk (fun s => s.mem)
  have h₅ := (frame_shear n K).smooth (polar_coord_coeff j).cnj hc hk (fun s => s.mem)
  have h₆ := (frame_boost n K).scale ↑(axis 0 j)
  exact ((((h₁.sub h₂).sub h₃).sub h₄).sub h₅).sub h₆

theorem long_force (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    FrameRate (fun s : SourcePoint n K => longForce s.M s.E s.f s.z) := by
  have h₁ := ((physical hc hk (frame_curvature n 2 (by decide))).cnj).scale 2
  have hb := boost_control n
  have hm := TiltSample.boost n hc hk
  have h₂ := (quadratic hc hk (hb.quadratic hb.cnj) (by norm_num)).scale 2
  have h₃ := (quadratic hc hk (hb.quadratic (spin_control n)) (by norm_num)).imag_pair
  have h₄ := (model_product hm hm.cnj).scale 2
  have h₅ := (model_product hm (TiltSample.spin_model n hc hk)).imag_pair
  have h₆ := ((frame_boost n K).smooth polarSpin_coeff hc hk (fun s => s.mem)).imag_pair
  apply (((h₁.add (h₂.add h₃)).sub (h₄.add h₅)).add h₆).eq
  intro s x
  simp only [longForce,longProduct,mul_assoc]
  rfl

theorem shift_force (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (j : Slot) :
    ShiftRate (fun s : SourcePoint n K => longCoordForce s.M s.E s.f s.z j) := by
  have h₁ := (quadratic hc hk ((boost_control n).cnj.quadratic (coord_control n j))
    (by norm_num)).real_pair
  have h₂ := (model_product (TiltSample.boost n hc hk).cnj
    (TiltSample.coord_model n hc hk j)).real_pair
  have h₃ := ((frame_boost n K).cnj.smooth (polar_coord_coeff j) hc hk
    (fun s => s.mem)).real_pair
  have h₄ := (shift_long n K).real_pair.scale (1/2 * ↑(axis 0 j))
  exact (next ((h₁.sub h₂).add h₃)).sub h₄

end Vacuum.Geometry.Spin.Spherical.Round.SourcePoint
