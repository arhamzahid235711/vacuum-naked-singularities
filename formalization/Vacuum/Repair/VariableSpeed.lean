module

public import Vacuum.Repair.NonlinearCone

/-!
# Uniform finite propagation bounds and exact first-order data for the physical patches
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {D D' : Set Event} {U V : Column ι}
    {z : Event} {t T R c : ℝ} {p : Space} {Q : Quasi ι}

namespace Quasi

theorem uniform_speed {K : Set Event} (hK : IsCompact K) (h : ∀ p ∈ K, Q.regular p) :
    ∃ c > (0:ℝ), ∀ p ∈ K, ∀ᶠ u in 𝓝 (p,(0 : State ι)), Signal c (Q.matrix u) := by
  have hk : IsCompact (K ×ˢ ({0} : Set (State ι))) := hK.prod isCompact_singleton
  have hb (a : Index × ι × ι) : Bounded (K ×ˢ ({0} : Set (State ι))) (Q.A a.1 a.2.1 a.2.2) := by
    apply bounded_compact hk
    rintro ⟨p,u⟩ ⟨hp,rfl : u = 0⟩
    exact (((h p hp).1.self_of_nhds.1 ..).1.continuousAt).continuousWithinAt
  obtain ⟨M,hM,hm⟩ := Dominated.uniform _ (fun _ _ => zero_le_one) hb
  let B := M+1
  have hp : 0 ≤ B := by unfold B; positivity
  refine ⟨1+matrixCost ι B,add_pos_of_pos_of_nonneg one_pos (matrixCost_nonneg _ hp),?_⟩
  intro p hk
  have hq : ∀ᶠ u in 𝓝 (p,(0 : State ι)), ∀ k i j, |Q.A k i j u| ≤ B :=
    eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((h p hk).1.self_of_nhds.1 k i j).1.continuousAt.abs.eventually
        (Iic_mem_nhds (by
          have ht := hm (k,i,j) (p,0) ⟨hk,rfl⟩
          simp only [mul_one] at ht
          exact lt_of_le_of_lt ht (lt_add_one _)))
  filter_upwards [hq] with u hu
  intro y v
  exact (signal_of_bound (A:=Q.matrix u) hp hu y v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)) (total_nonneg _))

theorem Solution.restrict (h : Q.Solution D U) (hs : D' ⊆ D) : Q.Solution D' U :=
  ⟨fun i z hz => h.regular i z (hs hz),fun z hz => h.valid z (hs hz),
    fun z hz => h.solve z (hs hz)⟩

theorem Solution.local {S : Set Event}
    (h : ∀ z ∈ S, ∃ D : Set Event, ∃ V, Q.Solution D V ∧ z ∈ D ∧
      ∀ i, U i =ᶠ[𝓝 z] V i) : Q.Solution S U := by
  constructor
  · intro i z hz
    obtain ⟨_,_,hs,hy,he⟩ := h z hz
    exact (hs.regular i z hy).congr_of_eventuallyEq (he i)
  · intro z hz
    obtain ⟨_,V,hs,hy,he⟩ := h z hz
    rw [show record U z = record V z from Prod.ext rfl
      (funext fun i => (he i).eq_of_nhds)]
    exact hs.valid z hy
  intro z hz i
  obtain ⟨_,V,hs,hy,he⟩ := h z hz
  rw [Hyper.td_congr (he i),hs.solve z hy i]
  have ha : atPoint (sliceAt U z.1) z.2 = atPoint (sliceAt V z.1) z.2 :=
    funext fun i => (he i).eq_of_nhds
  have hd (j k) : diff k (sliceAt U z.1 j) z.2 = diff k (sliceAt V z.1 j) z.2 :=
    sd_congr k (he j)
  simp only [rhs,ha,hd]

end Quasi

theorem Equation.Solution.agreement {Q : Equation ι} (h : Q.Solution D U) (g : Q.Solution D' V)
    (ha : around t T p R ⊆ D) (hb : around t T p R ⊆ D')
    (hc : 0 ≤ c) (hv : ∀ z ∈ around t T p R,
      Signal c (Q.system.matrix (record (Q.lift U) z)))
    (he : ∀ y, ‖y-p‖ < R → ∀ i, U i (t,y) = V i (t,y))
    (hd : ∀ y, ‖y-p‖ < R → ∀ i, td (U i) (t,y) = td (V i) (t,y))
    (ht : |z.1-t| < T) (hx : ‖z.2-p‖ + c*|z.1-t| < R) :
    ∀ i, U i z = V i z := by
  have hi (x : Space) (hx : ‖x-p‖ < R) (i : Slot ι) :
      Q.lift U i (t,x) = Q.lift V i (t,x) := by
    rcases i with ⟨i,_|(_|d)⟩
    · exact he _ hx i
    · exact hd _ hx i
    have hs : atTime (U i) t =ᶠ[𝓝 x] atTime (V i) t := by
      filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt
        (x:=x) |>.eventually (gt_mem_nhds hx)] with y hy
      exact he _ hy i
    have ht : record U (t,x) = record V (t,x) := Prod.ext rfl (funext (he _ hx))
    simp only [lift,ht,sd,diff,hs.fderiv_eq]
  exact fun i => h.lifted_patch.as_quasi.agreement g.lifted_patch.as_quasi ha hb hc hv hi ht hx
    (i,qSlot)

end LocalWave
end Vacuum.Repair
