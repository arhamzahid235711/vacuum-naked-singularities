module

public import Vacuum.Repair.Equation

/-!
# Induction in time regularity with unrestricted spatial differentiability
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

def joint (F : Fields ℝ) (z : Event) := F z.1 z.2

def Joint (n : ℕ) (T : ℝ) (F : Fields ℝ) : Prop :=
  ∀ z ∈ slab T, ContDiffAt ℝ n (joint F) z

structure TimeOrder (n : ℕ) (T : ℝ) (F : Fields ℝ) : Prop where
  slices : Nice F
  jets : ∀ w, Joint n T (partJet w F)

variable {n : ℕ} {T : ℝ} {F G : Fields ℝ}

namespace Joint

lemma add (h : Joint n T F) (k : Joint n T G) : Joint n T (F+G) :=
  fun z hz => (h z hz).add (k z hz)

lemma mul (h : Joint n T F) (k : Joint n T G) : Joint n T (F*G) :=
  fun z hz => (h z hz).mul (k z hz)

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Fields ℝ)
    (h : ∀ i ∈ s, Joint n T (f i)) : Joint n T (fun t x => ∑ i ∈ s, f i t x) :=
  fun z hz => ContDiffAt.sum (f := fun i => joint (f i)) (s := s) fun i hi => h i hi z hz

lemma jet_sum {ι : Type*} (s : Finset ι) (f : ι → Fields ℝ)
    (hf : ∀ i ∈ s, Nice (f i)) (w : Word)
    (h : ∀ i ∈ s, Joint n T (partJet w (f i))) :
    Joint n T (partJet w (fun t x => ∑ i ∈ s, f i t x)) := by
  rw [partJet_sum s f hf]
  exact sum s (fun i => partJet w (f i)) h

lemma jet_product (hf : Nice F) (hg : Nice G) (w : Word)
    (h : ∀ u v : Word, u.length+v.length = w.length →
      Joint n T (partJet u F * partJet v G)) :
    Joint n T (partJet w (F*G)) :=
  estimate_product Joint.add hf hg w h

lemma combine_regular {Y : Index → Fields ℝ} (h : Joint n T F) (k : ∀ i, Joint n T (Y i))
    {z : Event} (hz : z ∈ slab T) :
    ContDiffAt ℝ n (fun y => combine (joint F y) (fun i => joint (Y i) y)) z := by
  apply ContDiffAt.add
  · exact (h z hz).smul contDiffAt_const
  exact ContDiffAt.sum (s := Finset.univ) (fun i _ => (k i z hz).smul contDiffAt_const)

end Joint

namespace TimeOrder

lemma add (h : TimeOrder n T F) (k : TimeOrder n T G) : TimeOrder n T (F+G) := by
  refine ⟨h.slices.add k.slices,fun w => ?_⟩
  rw [partJet_add h.slices k.slices]
  exact (h.jets w).add (k.jets w)

lemma mul (h : TimeOrder n T F) (k : TimeOrder n T G) : TimeOrder n T (F*G) :=
  ⟨h.slices.mul k.slices,fun w => Joint.jet_product h.slices k.slices w
    (fun u v _ => (h.jets u).mul (k.jets v))⟩

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Fields ℝ)
    (h : ∀ i ∈ s, TimeOrder n T (f i)) : TimeOrder n T (fun t x => ∑ i ∈ s, f i t x) :=
  ⟨fun t => ContDiff.sum (s := s) (fun i hi => (h i hi).slices t),
    fun w => Joint.jet_sum s f (fun i hi => (h i hi).slices) w (fun i hi => (h i hi).jets w)⟩

lemma derivative (h : TimeOrder n T F) (k : Index) : TimeOrder n T (partJet [k] F) := by
  refine ⟨h.slices.jet _,fun w => ?_⟩
  rw [← partJet_append]
  exact h.jets _

lemma fixed {f : Scalar} (hf : ContDiff ℝ ∞ f) : TimeOrder n T (fun _ => f) :=
  ⟨fun _ => hf,fun w z _ =>
    (contDiff_infty.mp (jet_smooth hf w) n).contDiffAt.comp z contDiffAt_snd⟩

end TimeOrder

end Wave
end Vacuum.Repair
