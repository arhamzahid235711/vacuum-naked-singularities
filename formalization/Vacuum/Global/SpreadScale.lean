module

public import Vacuum.Global.AmbientScale

/-!
# Connected propagation of the centre bound (MS-R2)

All comparisons use compact coordinate balls chosen before the
scale parameter. The target chart is fixed and the source chart may
vary along the connected region.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

theorem ScalingPatch.exists_ball {Y : Type*} [TopologicalSpace Y]
    {A D : CoordinateData} {e : OpenPartialHomeomorph Y R4} {z q : R4}
    {W : Set R4} (hw : W ∈ 𝓝 z) (ha : A.RegularAt z) (hd : D.RegularAt q)
    (he : q ∈ e.target) :
    ∃ r R M : ℝ, 0 < r ∧ closedBall z r ⊆ W ∧
      ScalingPatch A D e (closedBall z r) q R (2*r) M := by
  let M := 1 + ‖A.Γ z‖ + ‖D.Γ q‖
  have hm : 0 < M := by dsimp [M]; positivity
  have h₁ : ‖A.Γ z‖ < M := by dsimp [M]; linarith [norm_nonneg (D.Γ q)]
  have h₂ : ‖D.Γ q‖ < M := by dsimp [M]; linarith [norm_nonneg (A.Γ z)]
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hw
    ((ContinuousAt.norm (f := A.Γ) ha.symbol).tendsto.eventually (eventually_lt_nhds h₁)))
  obtain ⟨R,hR,hR'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem
    (e.open_target.mem_nhds he) ((ContinuousAt.norm (f := D.Γ) hd.symbol).tendsto.eventually (eventually_lt_nhds h₂)))
  let r := min b (1/(48*M))
  have hr : 0 < r := lt_min hb (by positivity)
  have hr' := closedBall_subset_closedBall (x := z) (show r ≤ b from min_le_left ..)
  refine ⟨r,R,M,hr,fun _ hx => (hb' (hr' hx)).1,convex_closedBall _ _,
    by positivity,?_,hR,fun _ hy => (hR' hy).1,hm.le,?_,?_,?_⟩
  · intro x hx y hy
    rw [← dist_eq_norm]
    exact (dist_triangle_right y x z).trans
      (by linarith only [mem_closedBall.mp hx,mem_closedBall.mp hy])
  · exact fun _ hx => le_of_lt (hb' (hr' hx)).2
  · exact fun _ hy => le_of_lt (hR' hy).2
  have h : r * (48*M) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  linarith only [h]

namespace Ambient.Scaling
variable {X I Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Ambient X I} {N : Ambient Y J} {U : Set X} {F : ℝ → X → Y}
  {x o : X} {q : R4} {i : I} {j : J}
  (h : A.Scaling N U F)
include h

/-- The extra neighborhood allows the source ball to be chosen
inside a smoother open cell if desired. -/
theorem patch (hx : x ∈ U) (hi : x ∈ (A.base i).source)
    (hq : q ∈ (N.base j).target) {W : Set R4} (hw : W ∈ 𝓝 (A.base i x)) :
    ∃ r R M : ℝ, 0 < r ∧ closedBall (A.base i x) r ⊆ W ∧
      ScalingPatch (A.data i) (N.data j) (N.base j)
        (closedBall (A.base i x) r) q R (2*r) M ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ScaleMap (A.data i) (N.data j) (N.base j)
        (closedBall (A.base i x) r) (A.inCoords i F t) t) := by
  have ht := (A.base i).map_source hi
  have hv := (A.base i).symm.continuousAt ht
  have hm := hv.preimage_mem_nhds (h.region.mem_nhds
    (show (A.base i).symm (A.base i x) ∈ U by rwa [(A.base i).left_inv hi]))
  obtain ⟨r,R,M,hr,he,hp⟩ := ScalingPatch.exists_ball
    (inter_mem hw (inter_mem ((A.base i).open_target.mem_nhds ht) hm))
    (A.regular i _ ht).toRegularAt (N.regular j _ hq).toRegularAt hq
  exact ⟨r,R,M,hr,fun _ hz => (he hz).1,hp,
    h.scaleMap (fun _ hz => (he hz).2.1) (fun _ hz => (he hz).2.2) j⟩

variable [T2Space Y]

theorem nearby (hx : x ∈ U) (hq : q ∈ (N.base j).target) :
    ∀ᶠ y in 𝓝[U] x, A.SmallAt (N.base j) q F x ↔ A.SmallAt (N.base j) q F y := by
  obtain ⟨i,hi⟩ := A.cover x
  obtain ⟨r,R,M,hr,-,hp,hm⟩ := h.patch hx hi hq univ_mem
  have hz := mem_closedBall_self (x := A.base i x) hr.le
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((A.base i).open_source.mem_nhds hi),
    mem_nhdsWithin_of_mem_nhds ((A.base i).continuousAt hi |>.preimage_mem_nhds
      (closedBall_mem_nhds _ hr))] with y hy hyi hyr
  rw [h.smallAt_iff hx hi,h.smallAt_iff hy hyi]
  exact ⟨fun hs => hp.spread hm hz hs hyr,fun hs => hp.spread hm hyr hs hz⟩

theorem spread (ho : o ∈ U) (hq : q ∈ (N.base j).target)
    (hs : A.SmallAt (N.base j) q F o) (hx : x ∈ U) : A.SmallAt (N.base j) q F x := by
  exact (h.joined.induction₂ (fun a b => A.SmallAt (N.base j) q F a ↔
    A.SmallAt (N.base j) q F b) (fun _ ht => h.nearby ht hq)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ho hx).mp hs

end Ambient.Scaling
end Vacuum.Global
