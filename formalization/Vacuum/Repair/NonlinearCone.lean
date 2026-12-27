module

public import Vacuum.Repair.VariablePatch

/-!
# Finite speed for variable quasilinear systems on their actual solution ranges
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

lemma compact_cost {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    {A B : Event → X} {S : Set Event} (hs : IsCompact S)
    (ha : ContinuousOn A S) (hb : ContinuousOn B S)
    (hu : ∀ z ∈ S, ContDiffAt ℝ ∞ f (A z)) (hv : ∀ z ∈ S, ContDiffAt ℝ ∞ f (B z)) :
    ∃ K ≥ (0:ℝ), ∀ z ∈ S, |f (A z)-f (B z)| ≤ K * dist (A z) (B z) := by
  have hk := (hs.image_of_continuousOn ha).union (hs.image_of_continuousOn hb)
  have hl : LocallyLipschitzOn (A '' S ∪ B '' S) f := by
    intro a hx
    have he : ContDiffAt ℝ ∞ f a := by
      rcases hx with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
      · exact hu z hz
      exact hv z hz
    obtain ⟨C,s,ht,hc⟩ := (contDiffAt_infty.mp he 1).exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds ht,hc⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hk
  refine ⟨K,K.val_nonneg,fun z hz => ?_⟩
  rw [← Real.dist_eq]
  exact hK.dist_le_mul _ (.inl ⟨z,hz,rfl⟩) _ (.inr ⟨z,hz,rfl⟩)

namespace Quasi.Shifted

variable (h : Q.Shifted t T p R U) (g : Q.Shifted t T p R V)
include h g

lemma lower_bound {f : Base ι → ℝ}
    (hu : ∀ z ∈ cyl T p R, ContDiffAt ℝ ∞ f (translate t z,evaluate U z))
    (hv : ∀ z ∈ cyl T p R, ContDiffAt ℝ ∞ f (translate t z,evaluate V z))
    {u b : ℝ} (ht : u < T) (hb : b < R) :
    Dominated (cyl u p b) (magnitude (U-V))
      (fun z => f (translate t z,evaluate U z)-f (translate t z,evaluate V z)) := by
  let S := Icc (-u) u ×ˢ closedBall p b
  have hk : IsCompact S := isCompact_Icc.prod (isCompact_closedBall ..)
  have hs : S ⊆ cyl T p R := by
    intro z hz
    have hx : ‖z.2-p‖ ≤ b := by simpa [mem_closedBall,dist_eq_norm] using hz.2
    exact ⟨(abs_le.mpr hz.1).trans_lt ht,hx.trans_lt hb⟩
  have hc : cyl u p b ⊆ S := fun z hz =>
    ⟨abs_le.mp hz.1.le,by simpa [mem_closedBall,dist_eq_norm] using hz.2.le⟩
  have cont (W : Column ι) (h : Q.Shifted t T p R W) :
      ContinuousOn (fun z => (translate t z,evaluate W z)) S := fun z hz =>
    ((translate_smooth t).contDiffAt.prodMk
      (smooth_evaluate (fun i => h.regular i z (hs hz)))).continuousAt.continuousWithinAt
  obtain ⟨K,hK,hk⟩ := compact_cost hk (cont U h) (cont V g) (f:=f)
    (fun z hz => hu z (hs hz)) (fun z hz => hv z (hs hz))
  refine ⟨K,hK,fun z hz => ?_⟩
  have hh := hk z (hc hz)
  rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg),dist_eq_norm] at hh
  exact hh

lemma remainder_eq (hz : z ∈ cyl T p R) (i : ι) :
    remainder (Q.freeze t U) (U-V) i z =
      (∑ j, ∑ k, (Q.A k i j (translate t z,evaluate U z) -
        Q.A k i j (translate t z,evaluate V z)) * sd k (V j) z)
        + (Q.F i (translate t z,evaluate U z) - Q.F i (translate t z,evaluate V z)) := by
  rw [remainder,Pi.sub_apply,td_sub (h.regular i z hz) (g.regular i z hz),
    h.solve z hz i,g.solve z hz i,act_sub _ (fun j => h.regular j z hz) (fun j => g.regular j z hz)]
  simp only [act,Quasi.freeze,sub_mul,Finset.sum_sub_distrib]
  ring

lemma residual {u b : ℝ} (hu : u < T) (hb : b < R) (i : ι) :
    Dominated (cyl u p b) (magnitude (U-V)) (remainder (Q.freeze t U) (U-V) i) := by
  have hd (k j) := h.lower_bound g (f:=Q.A k i j)
    (fun z hz => ((h.valid z hz).1 k i j).1) (fun z hz => ((g.valid z hz).1 k i j).1) hu hb
  have he (j k) := (hd k j).mul (((g.regular j).space k).bounded hu hb)
  let D : ι → Index → Spacetime := fun j k z =>
    (Q.A k i j (translate t z,evaluate U z) - Q.A k i j (translate t z,evaluate V z)) *
      sd k (V j) z
  have hs := Dominated.sum (fun j z => ∑ k, D j k z)
    (fun j => Dominated.sum (D j) (he j))
  have hf := h.lower_bound g (f:=Q.F i)
    (fun z hz => (h.valid z hz).2 i) (fun z hz => (g.valid z hz).2 i) hu hb
  exact (hs.add hf).congr (fun z hz => (h.remainder_eq g (cyl_subset hu.le hb.le hz) i).symm)

theorem agreement (hc : 0 ≤ c)
    (hv : ∀ z ∈ cyl T p R, Signal c (Q.matrix (translate t z,evaluate U z)))
    (he : ∀ y, ‖y-p‖ < R → ∀ i, U i (0,y) = V i (0,y))
    (ht : |z.1| < T) (hx : ‖z.2-p‖ + c*|z.1| < R) :
    ∀ i, U i z = V i z := by
  have hh := local_unique (Y := U-V) (A := Q.freeze t U)
    (fun i z hz => (h.regular i z hz).sub (g.regular i z hz)) h.leading
    (fun z hz k i j => ((h.valid z hz).1 k i j).2) hc hv
    (fun _ hu _ hb i => h.residual g hu hb i)
    (fun y hy i => sub_eq_zero.mpr (he y hy i)) ht hx
  exact fun i => sub_eq_zero.mp (hh i)

end Quasi.Shifted

theorem Quasi.Solution.agreement (h : Q.Solution D U) (g : Q.Solution D' V)
    (ha : around t T p R ⊆ D) (hb : around t T p R ⊆ D')
    (hc : 0 ≤ c) (hv : ∀ z ∈ around t T p R, Signal c (Q.matrix (record U z)))
    (he : ∀ y, ‖y-p‖ < R → ∀ i, U i (t,y) = V i (t,y))
    (ht : |z.1-t| < T) (hx : ‖z.2-p‖ + c*|z.1-t| < R) :
    ∀ i, U i z = V i z := by
  have hh := (h.shifted ha).agreement (g.shifted hb) (z:=(z.1-t,z.2)) hc
    (fun _ hz => hv _ (around_shift t hz))
    (fun y hy i => by simpa [timed,translate] using he y hy i) ht hx
  simpa [timed,translate] using hh

end LocalWave
end Vacuum.Repair
