module

public import Vacuum.Repair.OpenStrip

/-!
# Time overlap equality and extension by a uniform number of physical chart units
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {m : ℕ} {t a ℓ M M' c : ℝ}
    {Y Z : Column ι} {Q : Quasi ι} {P : Base ι → Prop}

namespace Quasi

def band (a t : ℝ) := Ioo (-a) (t+a)

def splice (t : ℝ) (Y Z : Column ι) : Column ι := fun i z => if z.1 ≤ t then Y i z else Z i z

namespace Whole
variable {I J : Set ℝ}

lemma mono (h : Q.Whole P m ℓ c M I Y) (he : M ≤ M') :
    Q.Whole P m ℓ c M' I Y :=
  ⟨h.solve,h.valid,h.speed,fun _ hs => (h.estimate _ hs).mono he⟩

lemma restrict (h : Q.Whole P m ℓ c M I Y) (hi : J ⊆ I) :
    Q.Whole P m ℓ c M J Y :=
  ⟨h.solve.restrict (fun _ hz => hi hz),fun _ hz => h.valid _ (hi hz),
    fun _ hz => h.speed _ (hi hz),fun _ hz => h.estimate _ (hi hz)⟩

theorem overlap (h : Q.Whole P m ℓ c M I Y) (g : Q.Whole P m ℓ c M' J Z)
    (hi : period t a ⊆ I) (hj : period t a ⊆ J)
    (hc : 0 ≤ c) (he : sliceAt Y t = sliceAt Z t) {z : Event} (hz : |z.1-t| < a) (i : ι) :
    Y i z = Z i z := by
  let R := c*|z.1-t|+1
  exact h.solve.agreement g.solve (p:=z.2) (R:=R) (T:=a) (t:=t)
    (fun _ hx => hi hx.1) (fun _ hx => hj hx.1) hc (fun _ hx => h.speed _ (hi hx.1))
    (fun y _ i => congrFun (congrFun he i) y) hz
    (by simp only [sub_self,norm_zero,zero_add]; exact lt_add_one _) i

theorem join (h : Q.Whole P m ℓ c M (band a t) Y)
    (g : Q.Whole P m ℓ c M (period t (2*a)) Z)
    (ha : 0 < a) (ht : 0 ≤ t) (hc : 0 ≤ c) (he : sliceAt Z t = sliceAt Y t) :
    Q.Whole P m ℓ c M (band a (t+a)) (splice t Y Z) ∧
      sliceAt (splice t Y Z) 0 = sliceAt Y 0 := by
  have hi : period t a ⊆ band a t := by
    intro s hs
    have hh := abs_lt.mp (show |s-t| < a from hs)
    exact ⟨by linarith,by linarith⟩
  have hj : period t a ⊆ period t (2*a) :=
    fun s hs => lt_trans (show |s-t| < a from hs) (by linarith)
  have left (s) (hs : s ∈ band a (t+a)) (hh : s ≤ t) : s ∈ band a t :=
    ⟨hs.1,by linarith⟩
  have right (s) (hs : s ∈ band a (t+a)) (hh : ¬s ≤ t) : s ∈ period t (2*a) := by
    change |s-t| < 2*a
    apply abs_lt.mpr
    have := hs.2
    constructor <;> linarith
  have old (z : Event) (hz : z.1 ≤ t) (i : ι) : splice t Y Z i =ᶠ[𝓝 z] Y i := by
    have hh : ∀ᶠ y : Event in 𝓝 z, y.1 < t+a :=
      continuous_fst.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hh] with y hy
    rw [splice]
    split
    · rfl
    exact (h.overlap g hi hj hc he.symm (abs_lt.mpr ⟨by linarith,by linarith⟩) i).symm
  have new (z : Event) (hz : ¬ z.1 ≤ t) (i : ι) : splice t Y Z i =ᶠ[𝓝 z] Z i := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (not_le.mp hz))] with y hy
    exact ite_eq_right hy.not_ge
  have hs (s) (hb : s ∈ band a (t+a)) : Profile m ℓ M (sliceAt (splice t Y Z) s) := by
    by_cases hh : s ≤ t
    · rw [show sliceAt (splice t Y Z) s = sliceAt Y s from
        funext fun _ => funext fun _ => ite_eq_left hh]
      exact h.estimate _ (left _ hb hh)
    rw [show sliceAt (splice t Y Z) s = sliceAt Z s from
      funext fun _ => funext fun _ => ite_eq_right hh]
    exact g.estimate _ (right _ hb hh)
  have hv (z : Event) (hz : z.1 ∈ band a (t+a)) :
      P (record (splice t Y Z) z) ∧ Signal c (Q.matrix (record (splice t Y Z) z)) := by
    by_cases hh : z.1 ≤ t
    · rw [show record (splice t Y Z) z = record Y z from
        Prod.ext rfl (funext fun i => (old z hh i).eq_of_nhds)]
      exact ⟨h.valid z (left _ hz hh),h.speed z (left _ hz hh)⟩
    rw [show record (splice t Y Z) z = record Z z from
      Prod.ext rfl (funext fun i => (new z hh i).eq_of_nhds)]
    exact ⟨g.valid z (right _ hz hh),g.speed z (right _ hz hh)⟩
  refine ⟨⟨Solution.local ?_,fun z hz => (hv z hz).1,fun z hz => (hv z hz).2,hs⟩,?_⟩
  · intro z hz
    by_cases hh : z.1 ≤ t
    · exact ⟨_,_,h.solve,left _ hz hh,old z hh⟩
    exact ⟨_,_,g.solve,right _ hz hh,new z hh⟩
  funext i x
  exact ite_eq_left ht

end Whole
end Quasi
end LocalWave
end Vacuum.Repair
