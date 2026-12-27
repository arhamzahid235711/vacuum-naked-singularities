module

public import Vacuum.Geometry.RaySource
public import Vacuum.Geometry.RoundDelta
import Mathlib.Tactic.Ring

/-!
The polar cancellation for the incoming trace, including the
unshifted reference. This is used for the vertical drift terms
in the Codazzi estimate.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Complex Round
open scoped Topology ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {n : ℕ} {x : Vec}

theorem polar_steady (hx : x ∈ region) : Steady 0 0 x := by
  refine ⟨contDiffAt_const,?_,?_,fun i => differentiableAt_const _,fun i => ?_⟩
  · simpa only [shifted,Pi.zero_apply,sub_zero] using radius_pos hx
  · exact Eventually.of_forall fun _ => D_const ..
  · exact D_const ..

theorem polar_tilt : tiltTrace 0 = fun x => -rho x := by
  funext x
  simp [tiltTrace,rho,polar,shifted,div_eq_mul_inv]

theorem polar_delta (ho : OpticalAt M E x) :
    deltaTrace M E 0 =ᶠ[𝓝 x] connectionField M E .Bbar := by
  filter_upwards [ho.optical_near] with y hy
  change incomingTrace M E y - tiltTrace 0 y = onBarM M E y Coefficients.B + rho y
  rw [polar_tilt,sub_neg_eq_add,hy.Bbar_entry]
  rfl

theorem ClassicalAt.trace_source (h : ClassicalAt M E n x) :
    normal (connectionField M E .Bbar) =ᶠ[𝓝 x] fun y =>
      2 * (rho y * connectionField M E .Bbar y) -
      connectionField M E .Bbar y * connectionField M E .Bbar y -
      Bm M E y * conj (Bm M E y) := by
  filter_upwards [h.optical.optical_near,h.fixed,region_open.eventually_mem h.inside.1]
    with y hy h0 hr
  rw [normal,← D_congr (polar_delta hy),N_delta_trace hy h.vacuum h0 (polar_steady hr),
    (polar_delta hy).self_of_nhds,polar_tilt]
  ring

end Vacuum.Geometry.Spin.Spherical.Calc
