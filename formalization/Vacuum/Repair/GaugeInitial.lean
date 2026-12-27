module

public import Vacuum.Repair.EinsteinProjection

/-!
# Constraint propagation from a spacelike launch with prescribed harmonic lapse and shift rates
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def lapseRate (A : Data) (y : Space) :=
  2 * ∑ i, ∑ j, A.inv i j y * A.K y i j

def shiftRate (A : Data) (a : Index) (y : Space) :=
  ∑ i, ∑ j, A.inv i j y * A.first a i j y

structure HarmonicSlice (M : Lorentz) (s : Set Space) (A : Data) extends Slice M s A where
  time_rate : ∀ y ∈ s, P 0 (ge M 0 0) (face y) = lapseRate A y
  shift_rate : ∀ y ∈ s, ∀ i : Index, P 0 (ge M i.succ 0) (face y) = shiftRate A i y

variable {T R : ℝ} {p : Space} {U : Column Entry}
    {A : Data} {s : Set Space} {y : Space}

namespace Reduced
variable (h : Reduced T p R U)
include h

lemma gauge_trace (hs : HarmonicSlice h.M s A)
    (hy : y ∈ s) (hv : A.VacuumAt y) (l : Four) :
    gauge U l (face y) = 0 := by
  have he : gauge U l (face y) = ∑ i, ∑ j,
      invg h.M (face y) i j * lc h.M l i j (face y) := by
    simp only [h.lc_value (hs.domain _ hy),h.inv_eq,gauge_value]
  rw [he,hs.trace_split hy hv.nonsingular (fun i j => lc h.M l i j (face y))]
  cases l using Fin.cases with
  | zero =>
    simp only [hs.lc_lapse hy,hs.time_rate _ hy,hs.lc_normal hy,lapseRate]
    ring
  | succ l =>
    simp only [hs.lc_shift hy,hs.shift_rate _ hy,hs.lc_space hy,shiftRate]
    ring

lemma gauge_tangent (hs : HarmonicSlice h.M s A)
    (hv : ∀ y ∈ s, A.VacuumAt y) (hy : y ∈ s) (i : Index) (l : Four) :
    P i.succ (gauge U l) (face y) = 0 := by
  have he : gauge U l ∘ face =ᶠ[𝓝 y] fun _ => 0 :=
    (hs.isOpen.eventually_mem hy).mono fun z hz => h.gauge_trace hs hz (hv z hz) l
  rw [spatial_partial (h.gauge_regular (hs.domain _ hy) l) he]
  simp [diff]

lemma gauge_normal (hs : HarmonicSlice h.M s A)
    (hv : ∀ y ∈ s, A.VacuumAt y) (hy : y ∈ s) (l : Four) :
    P 0 (gauge U l) (face y) = 0 := by
  have hx := hs.domain _ hy
  have he : ∀ i j : Index, ricc h.M i.succ j.succ (face y) = 0 := by
    intro i j
    rw [h.reduced_ricci hx,h.gauge_tangent hs hv hy,h.gauge_tangent hs hv hy,
      add_zero,zero_div]
  have ht := hs.normal_zero hy (hv y hy) he l
  rw [h.reduced_ricci hx] at ht
  cases l using Fin.cases with
  | zero => linarith
  | succ k =>
    rw [h.gauge_tangent hs hv hy] at ht
    linarith

theorem gauge_initial (hs : HarmonicSlice h.M (ball p R) A)
    (hv : ∀ y ∈ ball p R, A.VacuumAt y) : GaugeZero p R U := by
  have hh {y} (hy : ‖y-p‖ < R) : y ∈ ball p R := by rwa [mem_ball,dist_eq_norm]
  constructor
  · intro y hy l
    exact h.gauge_trace hs (hh hy) (hv _ (hh hy)) l
  intro y hy l
  have hx := hs.domain y (hh hy)
  have hz : (0,y) ∈ cyl T p R := pack_mem.mp hx
  rw [← del_time (h.regular_H l _ hz),H,← slit_zero,del_pack 0 (h.gauge_regular hx l)]
  exact h.gauge_normal hs hv (hh hy) l

theorem vacuum_of_constraints (hs : HarmonicSlice h.M (ball p R) A)
    (hv : ∀ y ∈ ball p R, A.VacuumAt y) : h.physical.IsVacuum :=
  h.vacuum (h.gauge_initial hs hv)

end Reduced

end Einstein
end Vacuum.Repair
