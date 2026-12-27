module

public import Vacuum.Repair.SecondRows

/-!
# The unreduced wave system and equivalence for arbitrary smooth solutions
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

variable {ι : Type} [Fintype ι] {z : Event} {Q : Equation ι}
    {D : Set Event} {Y : Column (Slot ι)} {U : Column ι}

namespace Equation

def equation (Q : Equation ι) (U : Column ι) (z : Event) :=
  ∀ i, wave (Q.B (record U z)) (Q.C (record U z)) (U i) z = Q.F i (z,arguments U z)

structure Solution (Q : Equation ι) (D : Set Event) (U : Column ι) : Prop where
  domain : IsOpen D
  smooth : ∀ i, ∀ z ∈ D, SmoothAt (U i) z
  leading : ∀ z ∈ D, Q.principal (record U z)
  force : ∀ z ∈ D, ∀ i, ContDiffAt ℝ ∞ (Q.F i) (z,arguments U z)
  solve : ∀ z ∈ D, Q.equation U z

def lift (Q : Equation ι) (U : Column ι) : Column (Slot ι)
  | (i,none) => U i
  | (i,some none) => td (U i)
  | (i,some (some d)) => fun z => ∑ k, Q.L d k (record U z) * sd k (U i) z

theorem Consistent.solution (h : Q.Consistent D Y) : Q.Solution D (unknown Y) := by
  refine ⟨h.domain,fun i => h.smooth (i,qSlot),fun z hz => (h.valid z hz).1,fun z hz => ?_,
    fun z hz i => (h.kinematic.v_equiv hz i).mp (h.solve z hz _)⟩
  rw [← h.jet_read hz]
  exact (h.valid z hz).2

theorem Kinematic.m_equation (h : Q.Kinematic D Y) (hz : z ∈ D) (d : Index) (i : ι) :
    td (Y (i,dSlot d)) z = Q.evolve Y z (i,dSlot d) := by
  have he : move d Y i =ᶠ[𝓝 z] fun y => ∑ j, (Q.frame Y d j * sd j (unknown Y i)) y :=
    (h.domain.eventually_mem hz).mono fun _ hy => h.move_eq _ hy d i
  have hs : ∀ᶠ y in 𝓝 z, SmoothAt (unknown Y i) y :=
    (h.domain.eventually_mem hz).mono fun y hy => h.smooth (i,qSlot) y hy
  have hu := hs.self_of_nhds
  change td (move d Y i) z = _
  rw [td_congr he,td_sum (fun j => Q.frame Y d j * sd j (unknown Y i))
    (fun j => (h.frame_reg hz d j).mul (smooth_sd hu j)),m_row,lower,h.slopes z hz,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [td_mul (h.frame_reg hz d j) (smooth_sd hu j),← del_time (h.frame_reg hz d j),
    h.frame_del hz,mixed hs,sd_congr j (h.horizontal hz i),add_comm]
  rfl

theorem Kinematic.equiv (h : Q.Kinematic D Y) :
    Q.Patch D Y ↔ ∀ z ∈ D, Q.equation (unknown Y) z := by
  refine ⟨fun hp z hz i => (h.v_equiv hz i).mp (hp.solve z hz _),
    fun he => ⟨h.domain,h.smooth,h.valid,fun z hz i => ?_⟩⟩
  rcases i with ⟨i,_|(_|d)⟩
  · exact (h.time z hz i).trans (Q.u_row Y z i).symm
  · exact (h.v_equiv hz i).mpr (he z hz i)
  exact h.m_equation hz d i

namespace Solution

variable (h : Q.Solution D U)
include h

theorem lifted_slopes (hz : z ∈ D) : Q.slope (record (Q.lift U) z) = gradient U z := by
  funext a i
  cases a with
  | none => rfl
  | some k => exact Tri.invert (h.leading z hz).2.good (fun j => sd j (U i) z) k

lemma lifted_smooth (a : Slot ι) (hz : z ∈ D) : SmoothAt (Q.lift U a) z := by
  rcases a with ⟨i,_|(_|d)⟩
  · exact h.smooth i z hz
  · exact smooth_td (h.smooth i z hz)
  exact ContDiffAt.sum (s:=Finset.univ) fun k _ =>
    (((h.leading z hz).2.frame_reg d k).comp (f:=record U) z
      (smooth_record fun j => h.smooth j z hz)).mul (smooth_sd (h.smooth i z hz) k)

lemma lifted_kinematic : Q.Kinematic D (Q.lift U) := by
  refine ⟨h.domain,fun i _ hz => h.lifted_smooth i hz,fun z hz => ⟨h.leading z hz,?_⟩,
    fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ hz => h.lifted_slopes hz⟩
  rw [jetAt,h.lifted_slopes hz]
  exact h.force z hz

theorem lifted_patch : Q.Patch D (Q.lift U) := h.lifted_kinematic.equiv.mpr h.solve

end Solution
end Equation
end LocalWave
end Vacuum.Repair
