module

public import Vacuum.Repair.GradientRecovery

/-!
# Elimination of all moving-frame derivatives from the velocity equation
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
    {D : Set Event} {Y : Column (Slot ι)}

namespace Equation

/- These are algebraic identities for a lifted spacetime field. No
differential equation for that field is presupposed. -/
structure Kinematic (Q : Equation ι) (D : Set Event) (Y : Column (Slot ι)) : Prop where
  domain : IsOpen D
  smooth : ∀ i, ∀ z ∈ D, SmoothAt (Y i) z
  valid : ∀ z ∈ D, Q.suitable (record Y z)
  time : ∀ z ∈ D, ∀ i, td (unknown Y i) z = rateAt Y i z
  move_eq : ∀ z ∈ D, ∀ d i, move d Y i z = ∑ k, Q.frame Y d k z * sd k (unknown Y i) z
  slopes : ∀ z ∈ D, Q.slope (record Y z) = gradient (unknown Y) z

theorem Consistent.kinematic (h : Q.Consistent D Y) : Q.Kinematic D Y :=
  ⟨h.domain,h.smooth,h.valid,fun _ hz => h.time hz,fun _ hz => h.true_move hz,
    fun _ hz => h.gradient_read hz⟩

namespace Kinematic

variable (h : Q.Kinematic D Y)
include h

lemma horizontal (hz : z ∈ D) (i : ι) : td (unknown Y i) =ᶠ[𝓝 z] rateAt Y i :=
  (h.domain.eventually_mem hz).mono fun _ hy => h.time _ hy i

lemma jet_eq (hz : z ∈ D) : Q.jetAt (record Y z) = (z,arguments (unknown Y) z) := by
  rw [jetAt,h.slopes _ hz]
  rfl

lemma frame_reg (hz : z ∈ D) (d j : Index) : SmoothAt (Q.frame Y d j) z :=
  ((h.valid z hz).1.left d j).comp z (smooth_record (fun i => h.smooth i _ hz))

lemma frame_del (hz : z ∈ D) (d j : Index) (a : Axis) :
    del a (Q.frame Y d j) z = Q.vary d j a (record Y z) := by
  have hs (i) : SmoothAt (unknown Y i) z := h.smooth (i,qSlot) z hz
  have hh := del_chain hs (f:=Q.L d j) ((h.valid z hz).1.2.frame_reg d j) a
  rw [← h.slopes _ hz] at hh
  exact hh

lemma move_space (hz : z ∈ D) (d k : Index) (i : ι) :
    sd k (move d Y i) z =
      Q.lower d (some k) i (record Y z) +
      ∑ j, Q.frame Y d j z * sd k (sd j (unknown Y i)) z := by
  have he : move d Y i =ᶠ[𝓝 z] fun y => ∑ j, (Q.frame Y d j * sd j (unknown Y i)) y :=
    (h.domain.eventually_mem hz).mono fun _ hy => h.move_eq _ hy d i
  have hu : SmoothAt (unknown Y i) z := h.smooth (i,qSlot) z hz
  rw [sd_congr k he,sd_sum (fun j => Q.frame Y d j * sd j (unknown Y i))
    (fun j => (h.frame_reg hz d j).mul (smooth_sd hu j)),lower,h.slopes z hz,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sd_mul (h.frame_reg hz d j) (smooth_sd hu j),← del_space (h.frame_reg hz d j),
    h.frame_del hz]
  rfl

lemma symbol (hz : z ∈ D) (i : ι) :
    (∑ d, ∑ k, Q.frame Y d k z * (∑ j, Q.frame Y d j z * sd k (sd j (unknown Y i)) z)) =
      spatial (Q.C (record (unknown Y) z)) (unknown Y i) z := by
  have hg : Tri.Good (Q.C (record (unknown Y) z)) := (h.valid z hz).1.2.good
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,← hg.square k j]
  rfl

lemma principal (hz : z ∈ D) (i : ι) :
    (∑ d, ∑ k, Q.frame Y d k z * sd k (move d Y i) z) =
      Q.adjust i (record Y z) + spatial (Q.C (record (unknown Y) z)) (unknown Y i) z := by
  rw [← h.symbol hz]
  simp only [h.move_space hz,mul_add,Finset.sum_add_distrib]
  rfl

lemma v_equiv (hz : z ∈ D) (i : ι) :
    td (Y (i,tSlot)) z = Q.evolve Y z (i,tSlot) ↔
    wave (Q.B (record (unknown Y) z)) (Q.C (record (unknown Y) z)) (unknown Y i) z =
      Q.F i (z,arguments (unknown Y) z) := by
  have ht := h.horizontal hz i
  change td (rateAt Y i) z = _ ↔ _
  rw [v_row,h.principal hz,h.jet_eq hz,wave,td_congr ht,drift]
  simp_rw [fun k => sd_congr k ht]
  constructor <;> intro h' <;> linarith only [h']

end Kinematic
end Equation
end LocalWave
end Vacuum.Repair
