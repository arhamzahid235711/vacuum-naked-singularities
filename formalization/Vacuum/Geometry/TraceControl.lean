module

public import Vacuum.Geometry.TraceRates
import Mathlib.Tactic.Ring

/-!
The signed conormal coefficient hierarchy supplies all fields for
(U1), including the angular frame, the longitudinal connection and
the twist. The ordinary components of the drift are used here.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Filter
open scoped Topology ComplexConjugate

theorem shift_control (n : ℕ) (j : Slot) :
    Control n (fun s : Site n => U1.shiftPart s.E j) (fun s => s.geom n) := by
  have hh := velocity_control n le_rfl 1 j
  by_cases hj : j = 0
  · subst j
    apply (hh.smooth coeff.front).congr
    intro s
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (eventually_ne_nhds s.fields.off)] with y hy
    simp [U1.shiftPart,longitudinalCoord,U,velocity,field]
    exact mul_div_cancel₀ _ (ofReal_ne_zero.mpr hy)
  apply hh.eq
  intro s x
  simp [U1.shiftPart,longitudinalCoord,velocity,hj,field]

theorem longitudinal_control (n : ℕ) :
    Control n (fun s : Site n => longitudinal s.M s.E) (fun s => s.geom n) := by
  apply ((regular_entry n .AL le_rfl).cnj.factor 2).eq
  intro s x
  change 2 * conj (⟨boost s.M s.E 1 x/2,-rot s.M s.E 1 2 3 x/2⟩ : ℂ) = _
  apply Complex.ext <;> simp [longitudinal] <;> ring

theorem out_control (n : ℕ) :
    Control n (fun s : Site n => U1.outPart s.M s.E) (fun s => s.geom n) := by
  apply (regular_entry n .Cm le_rfl).cnj.eq
  intro s x
  change conj (onM s.M s.E x Coefficients.C - rho x) = _
  simp [U1.outPart,scalarL_eq,rho]

theorem out_shear_control (n : ℕ) :
    Control n (fun s : Site n => shapeShear s.M s.E 1) (fun s => s.geom n) := by
  apply (regular_entry n .Cbar le_rfl).cnj.eq
  intro s x
  rw [shearL_eq]
  rfl

theorem trans_control (n : ℕ) :
    Control n (fun s : Site n => Round.transverse s.M s.E) (fun s => s.geom n) := by
  apply ((regular_entry n .CL (by norm_num [Entry.exponent])).cnj.factor 2).eq
  intro s x
  rw [Site.connection,transverse_entry]
  simp only [map_mul,map_div₀,map_one,map_ofNat,starRingEnd_self_apply]
  ring

theorem U1.trace_germ {M : Lorentz} {E : Tetrad} {x : Vec} (h : OpticalAt M E x) :
    U1.trace.deviation M E =ᶠ[𝓝 x] connectionField M E .Bbar :=
  h.optical_near.mono fun y hy => by
    change shapeScalar M E 0 y - -rho y = _
    rw [trace_entry hy]
    ring

theorem U1.control (n : ℕ) (t : U1) :
    Control n (fun s : Site n => t.deviation s.M s.E) Site.traceRate := by
  cases t with
  | screen j => exact (CoeffBound.regular_part (coord_control n j)).of_regular
  | shift j => exact (shift_control n j).of_regular
  | boost =>
    exact (CoeffBound.regular_part (boost_control n)).of_regular.eq fun _ _ => (sub_zero _).symm
  | long => exact (longitudinal_control n).of_regular.eq fun _ _ => (sub_zero _).symm
  | spin => exact (CoeffBound.regular_part (spin_control n)).of_regular
  | trace =>
    exact (CoeffBound.shape_part (trace_control n)).of_shape.congr
      fun s => (trace_germ s.fields.optical).symm
  | outgoing => exact (out_control n).of_regular
  | shear => exact (out_shear_control n).of_regular.eq fun _ _ => (sub_zero _).symm
  | transverse => exact (trans_control n).of_regular.eq fun _ _ => (sub_zero _).symm
  | curvature i => exact (light_second n i.succ).of_light.eq fun _ _ => (sub_zero _).symm

end Vacuum.Geometry.Spin.Spherical.Calc
