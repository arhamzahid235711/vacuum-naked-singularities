module

public import Vacuum.Repair.Dominated

/-!
# Smooth systems on an open cylinder require no boundary derivative bounds
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {T R T' R' c : ℝ} {p : Space} {F : Spacetime}

lemma cyl_subset (hT : T' ≤ T) (hR : R' ≤ R) : cyl T' p R' ⊆ cyl T p R :=
  fun _ hz => ⟨hz.1.trans_le hT,hz.2.trans_le hR⟩

lemma Regular.shrink (h : Regular T p R F) (hT : T' ≤ T) (hR : R' ≤ R) :
    Regular T' p R' F := fun z hz => h z (cyl_subset hT hR hz)

lemma Regular.bounded (h : Regular T p R F) (hT : T' < T) (hR : R' < R) :
    Bounded (cyl T' p R') F := by
  have hk := (isCompact_Icc (a := -T') (b := T')).prod (isCompact_closedBall p R')
  have hh : ContinuousOn F (Icc (-T') T' ×ˢ closedBall p R') := by
    intro z hz
    have hx : ‖z.2-p‖ ≤ R' := by simpa [mem_closedBall,dist_eq_norm] using hz.2
    exact (h z ⟨(abs_le.mpr hz.1).trans_lt hT,hx.trans_lt hR⟩).continuousAt.continuousWithinAt
  apply (bounded_compact hk hh).restrict
  intro z hz
  exact ⟨abs_le.mp hz.1.le,by simpa [mem_closedBall,dist_eq_norm] using hz.2.le⟩

variable {ι : Type*} [Fintype ι] {A : Coefficients ι} {Y : Column ι}

def magnitude (Y : Column ι) (z : Event) := ‖evaluate Y z‖

lemma mag_nonneg (Y : Column ι) (z : Event) : 0 ≤ magnitude Y z := norm_nonneg _

lemma LinearPatch.of_dominated
    (hy : ∀ i, Regular T p R (Y i))
    (ha : ∀ k i j, Regular T p R (A k i j))
    (hs : ∀ z ∈ cyl T p R, ∀ k i j, A k i j z = A k j i z)
    (hc : 0 ≤ c) (hv : ∀ z ∈ cyl T p R, Signal c (coefficientsAt A z))
    (hd : ∀ k i j, Bounded (cyl T p R) (sd k (A k i j)))
    (hl : ∀ i, Dominated (cyl T p R) (magnitude Y) (remainder A Y i)) :
    ∃ M, LinearPatch T p R c M A Y := by
  obtain ⟨B,hB,hb⟩ := Dominated.uniform (fun q : Index × ι × ι => sd q.1 (A q.1 q.2.1 q.2.2))
    (e := 1) (fun _ _ => zero_le_one) (fun q => hd _ _ _)
  obtain ⟨K,hK,hk⟩ := Dominated.uniform _ (fun z _ => mag_nonneg Y z) hl
  refine ⟨B+K,hy,ha,hs,hc,hv,add_nonneg hB hK,fun z hz k i j => ?_, fun z hz i => ?_⟩
  · have he := hb (k,i,j) z hz
    simp only [Pi.one_apply,mul_one] at he
    exact he.trans (le_add_of_nonneg_right hK)
  exact (hk i z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (norm_nonneg _))

theorem local_unique
    (hy : ∀ i, Regular T p R (Y i))
    (ha : ∀ k i j, Regular T p R (A k i j))
    (hs : ∀ z ∈ cyl T p R, ∀ k i j, A k i j z = A k j i z)
    (hc : 0 ≤ c) (hv : ∀ z ∈ cyl T p R, Signal c (coefficientsAt A z))
    (hl : ∀ u < T, ∀ b < R, ∀ i, Dominated (cyl u p b) (magnitude Y) (remainder A Y i))
    (he : ∀ y, ‖y-p‖ < R → ∀ i, Y i (0,y) = 0)
    {z : Event} (ht : |z.1| < T) (hx : ‖z.2-p‖ + c*|z.1| < R) :
    ∀ i, Y i z = 0 := by
  obtain ⟨u,htu,hu⟩ := exists_between ht
  obtain ⟨b,hxb,hb⟩ := exists_between hx
  obtain ⟨M,hm⟩ := LinearPatch.of_dominated
    (fun i => (hy i).shrink hu.le hb.le) (fun k i j => (ha k i j).shrink hu.le hb.le)
    (fun z hz => hs z (cyl_subset hu.le hb.le hz)) hc
    (fun z hz => hv z (cyl_subset hu.le hb.le hz))
    (fun k i j => ((ha k i j).space k).bounded hu hb) (hl u hu b hb)
  exact hm.unique htu hxb (fun y hy => he y (hy.trans hb))


end Wave
end Vacuum.Repair
