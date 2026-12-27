module

public import Vacuum.Geometry.TiltAngular
import Mathlib.Tactic.Ring

/-!
Common mixed source majorants. The physical and comparison parts
are bounded separately. Only the drift uses the already transported
boost, so there is no circular dependence between the size estimates.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Set Filter
open scoped Topology ComplexConjugate

variable {n : ℕ} {K : Set Vec} {i : Slot}

namespace TiltSample

theorem gap_horizontal (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch)
    (hi : Horizontal i) :
    Fit (fun s : TiltSample n K => du i (tiltGap s.f)) := by
  have hr := trace_times (trace_times (tilt_direction n K hi) hc hk) hc hk
  apply (hr.scale (-1)).congr
  intro s
  filter_upwards [Calc.patch_open.eventually_mem (hk s.mem),
    s.regular.eventually (Inputs.finite _),
    (shifted_diff (s.regular.differentiableAt (by simp))).continuousAt.eventually
      (lt_mem_nhds s.positive)] with y hy hs hp
  have hρ : du i rho y = 0 := by
    rw [du,rho_derivative hy.1]
    rcases hi with rfl|rfl <;> simp [conormal]
  have hf := hs.differentiableAt (by simp)
  have hh : du i (tiltGap s.f) y = du i (tiltTrace s.f) y + du i rho y :=
    D_add _ (tiltTrace_diff hf hp) ((rho_coeff y hy).differentiableAt (by simp))
  rw [hh,hρ,add_zero,tilt_directional hf hp hi,neg_one_mul]

theorem gap_square (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch)
    (hi : Horizontal i) :
    Rated x n (fun s : TiltSample n K => du i (fun y => tiltGap s.f y * tiltGap s.f y))
      (fun s => size n s * size (low n) s) := by
  have hh := ((gap_horizontal n hc hk hi).nonlinear (gap n hc hk)).top
  apply (hh.scale 2).congr
  intro s
  have hd := gap_regular s.regular (hk s.mem) s.positive
  filter_upwards [hd.eventually (Inputs.finite _)] with y hy
  have he := hy.differentiableAt (by simp)
  unfold du
  rw [D_product he he]
  ring

end TiltSample

def transportSize (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  incomingCost n M E x + tiltSize n f z x * tiltSize (low n) f z x

def driftSize (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  transportSize n M E f z x + sumSq n (deltaBoost M E f z) x

namespace SourcePoint

def charge (s : SourcePoint n K) := transportSize n s.M s.E s.f s.z s.x

def later (s : SourcePoint n K) := driftSize n s.M s.E s.f s.z s.x

abbrev Charge (F : SourcePoint n K → Scalar) :=
  Rated loc n F (fun s => mag (-(5/6)) s.x * s.charge)

abbrev Later (F : SourcePoint n K → Scalar) :=
  Rated loc n F (fun s => mag (-(5/6)) s.x * s.later)

theorem charge_nonneg (s : SourcePoint n K) : 0 ≤ s.charge :=
  add_nonneg s.core_nonneg s.nonlinear_nonneg

theorem charge_later (s : SourcePoint n K) : s.charge ≤ s.later :=
  le_add_of_nonneg_right (sumSq_nonneg ..)

theorem singular_ge (s : SourcePoint n K) : 1 ≤ mag (-(5/6)) s.x :=
  (mag_zero _).symm.le.trans (mag_anti s.site.annular (by norm_num))

theorem physical_rate {F : Signal n} (hc : IsCompact K) (hk : K ⊆ Calc.patch)
    (h : StepTerm F) : Charge (fun s : SourcePoint n K => F s.site) := by
  obtain ⟨C,hC,he⟩ := Control.estimate h hc hk
  refine ⟨fun s => Control.regular h s.site,fun s => mul_nonneg (mag_nonneg ..) s.charge_nonneg,
    C,hC,fun s => ?_⟩
  exact (he s.site s.mem).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right s.nonlinear_nonneg) (mag_nonneg ..)) hC)

theorem model_rate {F : TiltSample n K → Scalar}
    (h : Rated TiltSample.x n F (fun s => s.size n * s.size (low n))) :
    Charge (fun s : SourcePoint n K => F s.toTiltSample) :=
  (h.pull toTiltSample).mono fun s => (le_add_of_nonneg_left s.core_nonneg).trans
    (le_mul_of_one_le_left s.charge_nonneg s.singular_ge)

end SourcePoint
end Vacuum.Geometry.Spin.Spherical.Round
