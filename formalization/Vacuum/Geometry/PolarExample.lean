module

public import Vacuum.Geometry.PolarVacuum
public import Vacuum.Geometry.TimeFlux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Non-vacuity of the simultaneous geometric shell hypotheses. In
particular, all inputs and their raw, weighted and commuted
representatives are evaluated on the genuine polar null frame.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Reference

open Shell Filter Set Complex
open scoped Topology

variable {x : Vec}

theorem normalized_wide (hv : 1 ≤ x 1) (hx : x 0/x 1 ≤ 1/3) (hm : |x 0/x 1| ≤ 1) :
    NormalizedAt spacetime field x := by
  have hp : 0 < x 1 := zero_lt_one.trans_le hv
  have hh := (div_le_iff₀ hp).mp hx
  have hr : x ∈ region := show 0 < x 1-x 0 from by linarith
  refine ⟨frame hr,rfl,Eventually.of_forall (fun y a => ?_),
    (region_open.eventually_mem hr).mono (fun _ hy => (model hy).parallel),hv,hx,hm⟩
  change form y (axis 0) a = _
  simp [form_apply]

theorem normalized (hv : 1 ≤ x 1) (hx : |x 0/x 1| ≤ 1/3) :
    NormalizedAt spacetime field x :=
  normalized_wide hv ((le_abs_self _).trans hx) (hx.trans (by norm_num))

theorem classical (n : ℕ) (hx : Annular x) : ClassicalAt spacetime field n x :=
  ⟨normalized_wide hx.scale.1 hx.band.upper hx.band.unit,hx,vacuum,form_regular _ _,
    field_regular hx.inside.1 _,Eventually.of_forall (fun _ => rfl)⟩

theorem connection_zero (hx : x ∈ region) (i : Entry) :
    connectionField spacetime field i x = 0 := by
  have h := model hx
  cases i <;> apply Complex.ext <;>
    simp [connectionField,Entry.extract,deviations,← Bm_entry,← Cbar_entry,
      onM,onBarM,h.alongL,h.first,h.second,Coefficients.A,Coefficients.B,
      Coefficients.C,Polar.Am,Polar.Abar] <;> ring

theorem curvature_zero (hx : x ∈ region) (i : Fin 5) :
    W spacetime field x i = 0 := by
  have he (i j k l : Slot) : components spacetime field x i j k l = 0 := by
    simp [components,Lorentz.rm,flat_curvature hx]
  fin_cases i <;> apply Complex.ext <;> simp [W,read,blade,he]

theorem correction_zero (hx : x ∈ region) : correction spacetime field x = 0 := by
  have h : Bm spacetime field x = 0 := connection_zero hx .Bm
  rw [correction,h,mul_zero]

theorem iter_zero (I : List Slot) : iter I (fun _ => 0) = fun _ => 0 := by
  induction I with
  | nil => rfl
  | cons i I ih => rw [iter,ih]; funext x; exact D_const _ _ _

theorem square_zero (n : ℕ) {f : Scalar} (h : ∀ᶠ y in 𝓝 x, f y = 0) :
    sumSq n f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := h
  rw [sumSq_congr he]
  simp [sumSq,iter_zero]

theorem geometry_zero (n : ℕ) (hx : x ∈ region) : geometrySum n spacetime field x = 0 := by
  have hv (ij : Slot × Slot) : sumSq n (Defect.velocities.field ij (velocity field)) x = 0 := by
    apply square_zero
    exact Eventually.of_forall fun _ => by simp [Defect.velocities,velocity]
  have hh (i : Entry) : sumSq n (scaledField spacetime field i) x = 0 := by
    apply square_zero
    filter_upwards [region_open.eventually_mem hx] with y hy
    rw [scaledField,connection_zero hy,mul_zero]
  simp [geometrySum,Defect.velocitySum,hv,hh]

theorem curvature_component_zero (n : ℕ) (hx : x ∈ region) (i : Fin 5) :
    sumSq n (fun y => W spacetime field y i) x = 0 :=
  square_zero n ((region_open.eventually_mem hx).mono fun _ hy => curvature_zero hy i)

theorem curvatureSum_zero (n : ℕ) (hx : x ∈ region) :
    curvatureSum n (W spacetime field) x = 0 := by
  rw [← curvature_total]
  simp [Inputs.total,packInputs,curvature_component_zero n hx]

theorem derivative_zero (n : ℕ) (hx : x ∈ region) :
    derivativeInput n spacetime field x = 0 := by
  have he : correction spacetime field =ᶠ[𝓝 x] (fun _ => 0) :=
    (region_open.eventually_mem hx).mono fun _ hy => correction_zero hy
  have hh (i : Slot) : sumSq n (du i (correction spacetime field)) x = 0 := by
    apply square_zero
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    rw [du,D_congr hy,D_const]
  simp [derivativeInput,hh]

theorem low_at (n : ℕ) (hx : Annular x) :
    LowAt n spacetime field x (fun _ => 0) (fun _ _ => 0) 0 := by
  refine ⟨classical n hx,?_,?_,?_,?_⟩ <;>
    simp [geometry_zero _ hx.inside.1,extreme,weightedLow,lighter,
      curvature_component_zero _ hx.inside.1]

end Vacuum.Geometry.Spin.Spherical.Calc.Reference
