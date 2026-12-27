module

public import Vacuum.Repair.WaveScaling

/-!
# Quadratic scaling of the full harmonic source, including the inverse derivative
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def pull (s : ℝ) (p : Space) (U : Column Entry) : Column Entry :=
  fun i => U i ∘ hom s p

def firstScale (s : ℝ) (w : Datum) : Datum := (w.1,s • w.2)

variable {T R t b s : ℝ} {p q a : Space} {U : Column Entry} {z : Event}

lemma pull_position (s : ℝ) (a : Space) (U : Column Entry) (z : Event) :
    evaluate (pull s a U) z = evaluate U (hom s a z) := rfl

lemma pull_arguments (h : ∀ i, SmoothAt (U i) (hom s a z)) :
    arguments (pull s a U) z = firstScale s (arguments U (hom s a z)) := by
  refine Prod.ext rfl ?_
  funext k i
  cases k with
  | none => exact pull_td (h i)
  | some j => exact pull_sd (h i) j

lemma christ_scale (s : ℝ) (w : Datum) (l i j : Four) :
    christ l i j (firstScale s w) = s * christ l i j w := by
  simp only [christ,entryDeriv,variation,firstScale,mean,Pi.smul_apply,smul_eq_mul]
  ring

lemma inverse_scale (s : ℝ) (w : Datum) (a k l : Four) :
    raisedD a k l (firstScale s w) = s * raisedD a k l w := by
  change fderiv ℝ (upper k l) w.1 (s • variation a w) = _
  rw [map_smul]
  rfl

lemma quadratic_scale (s : ℝ) (w : Datum) (i j k l : Four) :
    quadraticR i j k l (firstScale s w) = s^2 * quadraticR i j k l w := by
  simp only [quadraticR,christ_scale,Finset.mul_sum,show (firstScale s w).1 = w.1 from rfl]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma source_scale (s : ℝ) (w : Datum) (i j : Four) :
    source i j (firstScale s w) = s^2 * source i j w := by
  simp only [source,quadratic_scale,inverse_scale,christ_scale,Finset.mul_sum,
    show (firstScale s w).1 = w.1 from rfl]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma harmonic_scale (s : ℝ) (w : Datum) (i : Entry) :
    harmonic.F i (firstScale s w) = s^2 * harmonic.F i w := by
  simp only [harmonic,source_scale,show (firstScale s w).1 = w.1 from rfl,mul_div_assoc]

lemma Good.regular_model {w : Datum} (h : Good w.1) : RegularModel harmonic w :=
  ⟨fun k => (h.raised 0 k.succ).neg.div (h.raised 0 0) h.timelike.ne,
   fun k l => (h.raised k.succ l.succ).neg.div (h.raised 0 0) h.timelike.ne,
   fun i => (h.source_smooth i.1 i.2).div (h.raised 0 0) h.timelike.ne⟩

lemma Reduced.pulled (h : Reduced T p R U) (hs : ∀ z ∈ cyl t q b, hom s a z ∈ cyl T p R) :
    ClassicalWave harmonic t q b (pull s a U) := by
  refine ⟨fun i z hz => (h.solves.regular i _ (hs z hz)).comp _ (hom_smooth ..).contDiffAt,
    ?_,fun z hz => Good.regular_model (h.good _ (hs z hz))⟩
  intro z hz i
  have hx := hs z hz
  rw [pull_arguments (fun i => h.solves.regular i _ hx),harmonic_scale,pull_position,
    ← h.solves.equation _ hx i]
  exact wave_scale (h.solves.regular i) hx _ _

lemma Reduced.restrict (h : Reduced T p R U) (hs : cyl t q b ⊆ cyl T p R) :
    Reduced t q b U := by
  refine ⟨⟨fun i z hz => h.solves.regular i z (hs hz),fun z hz => h.solves.equation z (hs hz),
    fun z hz => h.solves.symbol z (hs hz),?_,?_⟩,fun z hz => h.good z (hs hz)⟩
  · exact fun k z hz => h.solves.smooth_B k z (hs hz)
  exact fun k l z hz => h.solves.smooth_C k l z (hs hz)

lemma Reduced.classical (h : Reduced T p R U) : ClassicalWave harmonic T p R U :=
  ⟨h.solves.regular,h.solves.equation,fun z hz => Good.regular_model (h.good z hz)⟩

end Einstein
end Vacuum.Repair
