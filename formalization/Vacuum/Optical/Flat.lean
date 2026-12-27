module

public import Vacuum.Optical.AffineTrace
public import Vacuum.Geometry.FlatCone

/-!
# Calibration of the affine metric

At the north pole of the stereographic Minkowski sky, in its unit
direction basis, the compactified ray is constant. The verification
of the physical realization uses an arbitrarily long actual null cone.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace Vacuum.Optical.Calibration
open Geometry

def model : Ray := ⟨fun s => s^2 • (1 : Screen),fun _ => 1,fun _ => 1⟩

theorem first : sdiff model.C = fun _ => 0 :=
  funext fun t => (HasScreenDerivAt.const 1 t).sdiff_eq

theorem second : model.second = fun _ => 0 := by
  rw [Ray.second,first]
  exact funext fun t => (HasScreenDerivAt.const 0 t).sdiff_eq

theorem regular : model.Regular := by
  constructor
  · intro s hs
    have hh := FlatCone.area_eq zero_lt_one s hs.le
    rw [FlatCone.metric] at hh
    simpa [model] using hh
  · intro s hs
    have hh := FlatCone.conformal_eq zero_lt_one s hs
    rw [FlatCone.metric] at hh
    exact hh
  · intro u _
    exact Matrix.det_one
  · exact fun _ _ => zero_lt_one
  · intro u _
    rw [first]
    exact HasScreenDerivAt.const _ _
  · exact fun u _ => differentiableAt_const _
  · filter_upwards with u
    rw [show sdiff (sdiff model.C) = _ from second,first]
    exact HasScreenDerivAt.const _ _

theorem realized (s : ℝ) (hs : 0 < s) : model.VacuumAt s := by
  have ht : 0 < s+1 := by linarith
  refine Ray.vacuum_of_launch (FlatCone.launch (s+1) ht) Lorentz.flat_vacuum
    ⟨hs,by change s < s+1; linarith⟩ (mem_univ _) (FlatCone.regular_cut ht hs) ?_
  exact Eventually.of_forall fun x => (FlatCone.metric ht x).symm

variable (D : Type*) [TopologicalSpace D]

theorem family : Family (fun _ : D => model) := by
  refine ⟨fun _ => regular,?_,fun _ _ _ => zero_lt_one⟩
  unfold jets Ray.jet
  simp only [first]
  simp only [model]
  fun_prop

def tube {ι : Type*} (l : Filter ι) (σ : ℝ) (hs : 0 < σ) :
    Tube l (fun _ _ => model) (fun _ : D => model) σ where
  z := fun _ _ => 1/2
  d := fun _ => 1/2
  C := 0
  R := 1
  positive := hs
  size := le_rfl
  width := zero_lt_one
  approx := Eventually.of_forall fun _ _ _ _ _ _ => by simp [second]
  limit := fun _ _ _ _ _ => by simp [second]
  moves := fun _ h => Eventually.of_forall fun _ _ => by simpa
  away := fun _ _ _ h => Eventually.of_forall fun _ _ _ _ _ => by simpa using h.le

theorem metric_nonempty : Nonempty (Data D) := ⟨Data.mark _ (family D)⟩

/-- A physical realization of the affine crossing criterion for any
positive exceptional parameter. The artificially designated cut is
regular in this model. -/
theorem north [CompactSpace D] (ξ : D) {a b c : ℝ} (ha : 0 < a)
    (hc : c ∈ Ioo a b) (i j : Fin 2) :
    Junction.NoImpulse a b c (fun s => cutShear model.G s i j)
      (fun s => -(markedCurvature model.G s i j + model.drift s i j)) := by
  have tr := tube D (atTop : Filter ℕ) 1 zero_lt_one
  refine (tr.affine_trace (d := fun _ => c) (family D) ?_
    (fun _ _ hs _ => realized _ hs) ξ).2 a b ha hc i j
  filter_upwards with n
  change ContinuousOn (fun p : D × ℝ => model.second p.2) (cyl D)
  rw [second]
  exact continuousOn_const

end Vacuum.Optical.Calibration
