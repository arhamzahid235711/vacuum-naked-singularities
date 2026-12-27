module

public import Vacuum.Repair.LaunchFace

/-!
# The exact lapse, shift, second fundamental form and vacuum development from compact samples
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {U : Column Entry} {A : Data} {T R : ℝ} {p y : Space}

namespace Reduced
variable (h : Reduced T p R U)
include h

lemma contains_face (ht : 0 < T) (hy : y ∈ ball p R) : face y ∈ h.M.domain := by
  apply pack_mem.mpr
  rw [mem_ball,dist_eq_norm] at hy
  exact ⟨by simpa,hy⟩

lemma time_entry (ht : 0 < T) (hy : y ∈ ball p R) (i j : Four) :
    P 0 (ge h.M i j) (face y) = mean (Rates U y) i j := by
  rw [h.metric_partial (h.contains_face ht hy),face,datum_pack]
  rfl

variable (hi : Initialized p R A U) (ht : 0 < T)
    (hv : ∀ y ∈ ball p R, A.VacuumAt y)
include hi ht hv

theorem slice : Slice h.M (ball p R) A := by
  refine ⟨isOpen_ball,fun _ hy => h.contains_face ht hy,
    fun _ hy => h.smooth (h.contains_face ht hy),?_,?_,?_,?_⟩
  · intro y hy
    rw [ge,h.metric_eq,hi.values y hy]
    exact block_lapse _
  · intro y hy i
    rw [ge,h.metric_eq,hi.values y hy]
    exact block_shift _ _
  · intro y hy i j
    rw [ge,h.metric_eq,hi.values y hy]
    exact block_metric (hv y hy).symmetric _ _
  intro y hy i j
  rw [h.time_entry ht hy,hi.rates y hy]
  exact block_normal (hv y hy).symmetric _ _

lemma initial_raised (hy : y ∈ ball p R) (i j : Index) :
    raised3 i j (row (sample A) y) = A.inv i j y := by
  rw [raised3,← hi.values y hy,← h.inv_eq]
  exact (h.slice hi ht hv).inv_space hy (hv _ hy).nonsingular _ _

theorem harmonic_slice : HarmonicSlice h.M (ball p R) A := by
  refine ⟨h.slice hi ht hv,?_,?_⟩
  · intro y hy
    rw [h.time_entry ht hy,hi.rates y hy]
    change (rate00 (row (sample A) y)+rate00 (row (sample A) y))/2 = _
    have he : rate00 (row (sample A) y) = lapseRate A y := by
      simp only [rate00,h.initial_raised hi ht hv hy]
      rfl
    rw [he]
    ring
  intro y hy i
  rw [h.time_entry ht hy,hi.rates y hy]
  change (rate0i i (row (sample A) y)+rate0i i (row (sample A) y))/2 = _
  have he : rate0i i (row (sample A) y) = shiftRate A i y := by
    simp only [rate0i,h.initial_raised hi ht hv hy,sample_christ,shiftRate]
  rw [he]
  ring

theorem harmonic_physical : HarmonicSlice h.physical (ball p R) A := by
  have hs := h.harmonic_slice hi ht hv
  refine ⟨⟨isOpen_ball,?_,hs.smooth,hs.lapse,hs.shift,hs.spatial,hs.normal⟩,
    hs.time_rate,hs.shift_rate⟩
  intro y hy
  apply pack_diamond.mpr
  rw [mem_ball,dist_eq_norm] at hy
  simp [hy,ht]

theorem physical_vacuum : h.physical.IsVacuum :=
  h.vacuum_of_constraints (h.harmonic_slice hi ht hv) hv

end Reduced

end Einstein
end Vacuum.Repair
