module

public import Vacuum.Repair.WaveSuitability

/-!
# Physical cylinder interior and pointwise formulas for every row of the reduced system
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

def interiorBox (q : Event) (ℓ T : ℝ) := {z : Event | |z.1-q.1| < T*ℓ ∧ ‖z.2-q.2‖ < 2*ℓ}

lemma interior_open (q : Event) (ℓ T : ℝ) : IsOpen (interiorBox q ℓ T) :=
  (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)

lemma interior_mem {q : Event} {ℓ T : ℝ} {z : Event} (hz : z ∈ interiorBox q ℓ T) :
    z ∈ zone q ℓ T := ⟨hz.1,hz.2.le⟩

variable {ι : Type} [Fintype ι] {Y : Column (Slot ι)} {Q : Equation ι}
    {D : Set Event} {z : Event}

def record (U : Column ι) (z : Event) : Base ι := (z,evaluate U z)

def unknown (Y : Column (Slot ι)) : Column ι := fun i => Y (i,qSlot)
def rateAt (Y : Column (Slot ι)) : Column ι := fun i => Y (i,tSlot)
def move (d : Index) (Y : Column (Slot ι)) : Column ι := fun i => Y (i,dSlot d)

namespace Equation

def evolve (Q : Equation ι) (Y : Column (Slot ι)) (z : Event) (i : Slot ι) :=
  (∑ j, ∑ k, Q.A k i j (record Y z) * sd k (Y j) z) + Q.source i (record Y z)

def frame (Q : Equation ι) (Y : Column (Slot ι)) (d k : Index) (z : Event) :=
  Q.L d k (record (unknown Y) z)

structure Patch (Q : Equation ι) (D : Set Event) (Y : Column (Slot ι)) : Prop where
  domain : IsOpen D
  smooth : ∀ i, ∀ z ∈ D, SmoothAt (Y i) z
  valid : ∀ z ∈ D, Q.suitable (record Y z)
  solve : ∀ z ∈ D, ∀ i, td (Y i) z = Q.evolve Y z i

lemma patch {q : Event} {m : ℕ} {ℓ T M : ℝ} {U : Wave.Field (Slot ι)} {W : ℝ → Wave.Field (Slot ι)}
    (h : Q.system.Box m q ℓ T M U W)
    (hs : ∀ z ∈ zone q ℓ T, Q.suitable (z,read W z)) :
    Q.Patch (interiorBox q ℓ T) (column W) :=
  ⟨interior_open ..,fun i z hz => h.base.smooth i z hz.1,
    fun z hz => hs z (interior_mem hz),fun z hz => h.equation z (interior_mem hz)⟩

lemma row (Q : Equation ι) (Y : Column (Slot ι)) (z : Event) (i : ι) (a : Mark) :
    Q.evolve Y z (i,a) =
      (∑ b, ∑ k, matrix (Q.B (record (unknown Y) z)) (Tri.frame (Q.C (record (unknown Y) z)))
        k a b * sd k (Y (i,b)) z) + Q.source (i,a) (record Y z) := by
  classical
  simp only [evolve,A,Slot,Fintype.sum_prod_type,ite_mul,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rfl

lemma u_row (Q : Equation ι) (Y : Column (Slot ι)) (z : Event) (i : ι) :
    Q.evolve Y z (i,qSlot) = rateAt Y i z := by
  rw [row]
  simp only [Mark,qSlot,matrix,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

lemma m_row (Q : Equation ι) (Y : Column (Slot ι)) (z : Event) (i : ι) (d : Index) :
    Q.evolve Y z (i,dSlot d) =
      (∑ k, Q.frame Y d k z * sd k (rateAt Y i) z) + Q.lower d none i (record Y z) := by
  rw [row]
  simp only [Mark,Axis,dSlot,Fintype.sum_option,matrix,zero_mul,Finset.sum_const_zero,
    zero_add,add_zero]
  rfl

lemma v_row (Q : Equation ι) (Y : Column (Slot ι)) (z : Event) (i : ι) :
    Q.evolve Y z (i,tSlot) =
      ((∑ k, 2 * Q.B (record (unknown Y) z) k * sd k (rateAt Y i) z) +
       ∑ d, ∑ k, Q.frame Y d k z * sd k (move d Y i) z) +
      (Q.F i (Q.jetAt (record Y z)) - Q.adjust i (record Y z)) := by
  rw [row]
  simp only [Mark,Axis,tSlot,Fintype.sum_option,matrix,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

lemma Patch.time (h : Q.Patch D Y) (hz : z ∈ D) (i : ι) :
    td (unknown Y i) z = rateAt Y i z := (h.solve z hz _).trans (Q.u_row Y z i)

end Equation
end LocalWave
end Vacuum.Repair
