module

public import Vacuum.Global.ChartLift

/-!
# Agreement on the entire old region near the support

A short straight timelike displacement to the past lands on the strict
side. Along that segment the past-set property keeps the old map defined.
The closed and open germ argument then transports the agreement back.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient
open Restart

variable {X Y I J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Ambient X I} {N : Ambient Y J} {i : I} {j : J}
  {r : X} {L : X → ℝ} {V W : Set X} {f g : X → Y} {R : M.DiamondOrder}

theorem straight_causal {x u : R4} {t : ℝ}
    (ht : line x u t ∈ (M.base i).target)
    (hu : (M.data i).timelike (line x u t) u) :
    M.CausalAt ((M.base i).symm ∘ line x u) t := by
  let e := M.base i
  have he : ContDiffAt ℝ 1 (line x u) t :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hc : e ∘ e.symm ∘ line x u =ᶠ[𝓝 t] line x u := by
    filter_upwards [he.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)] with s hs
    exact e.right_inv hs
  refine ⟨(e.symm.continuousAt ht).comp he.continuousAt,i,u,e.map_target ht,
    he.congr_of_eventuallyEq hc,(line_deriv _ _ _).congr_of_eventuallyEq hc,Or.inr ?_⟩
  change (M.data i).timelike (e (e.symm (line x u t))) u
  rw [e.right_inv ht]
  exact hu

theorem Decreasing.continuous (hl : M.Decreasing L r) :
    ∀ᶠ y in 𝓝 r, ContinuousAt L y := by
  obtain ⟨i,hi,hL,_⟩ := hl
  let e := M.base i
  filter_upwards [e.open_source.mem_nhds hi,
    (e.continuousAt hi).tendsto.eventually (hL.eventually (by norm_num))] with y hy hh
  apply (hh.continuousAt.comp (e.continuousAt hy)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hy] with z hz
  exact (congrArg L (e.left_inv hz)).symm

theorem Decreasing.agreement [T2Space Y] (h : M.Decreasing L r)
    (hN : N.SymbolsC1) (hp : R.Past V)
    (hf : M.LocalMapOn N f V) (hg : M.LocalMapOn N g W)
    (hw : W ∈ 𝓝 r) (he : ∀ᶠ x in 𝓝 r, L r < L x → f x = g x) :
    ∀ᶠ x in 𝓝 r, x ∈ V → f x = g x := by
  have hstrict : ∀ᶠ y in 𝓝 r, L r < L y → f =ᶠ[𝓝 y] g := by
    filter_upwards [h.continuous,he.eventually_nhds] with y hy hh hlt
    exact (hh.and (hy.eventually (eventually_gt_nhds hlt))).mono fun _ hz => hz.1 hz.2
  obtain ⟨i,hi,hL,u,hu,hd⟩ := h
  let e := M.base i
  let p := e r
  let ℓ := L ∘ e.symm
  have hr : p ∈ e.target := e.map_source hi
  have h₀ : ℓ p = L r := congrArg L (e.left_inv hi)
  have ht : transverse ℓ u p := ⟨hL,(hd _).trans_lt hu.1⟩
  have hbase : Tendsto e.symm (𝓝 p) (𝓝 r) := by
    simpa only [p,e.left_inv hi] using ((e.symm.continuousAt hr).tendsto)
  have hn := (e.open_target.eventually_mem hr).and
    ((CoordinateData.timelike_near (M.regular _ _ hr).toRegularAt hu).and
      ((hbase.eventually (eventually_mem_set.mpr hw)).and (hbase.eventually hstrict)))
  obtain ⟨B,hB,hplane⟩ := choose_plane ht (characteristic_tube (U := u) hn)
  subst u
  filter_upwards [e.open_source.eventually_mem hi,(e.continuousAt hi).tendsto.eventually hplane]
    with x hx hh hv
  let t := B.time (e x)
  let b := B.base (e x)
  let γ := e.symm ∘ line b B.U
  have ht' : 0 ≤ t := hh.1.le
  have hdest : γ t = x := by
    change e.symm (line (B.base (e x)) B.U (B.time (e x))) = x
    rw [B.destination,e.left_inv hx]
  have hc (s) (hs : s ∈ Icc 0 t) : M.CausalAt γ s :=
    straight_causal (hh.2.2 s hs).1 (hh.2.2 s hs).2.1
  have ha : ContinuousOn γ (Icc 0 t) := fun s hs => (hc s hs).1.continuousWithinAt
  have hs : γ '' Icc 0 t ⊆ V ∩ W := by
    rintro _ ⟨s,hs,rfl⟩
    have hrel : R.rel (γ s) (γ t) := R.contains (.segment hs.2 fun z hz =>
      hc z ⟨hs.1.trans hz.1,hz.2⟩)
    rw [hdest] at hrel
    exact ⟨hp _ _ hv hrel,(hh.2.2 s hs).2.2.1⟩
  have hstart : f =ᶠ[𝓝 (γ 0)] g := by
    apply (hh.2.2 0 (left_mem_Icc.mpr ht')).2.2.2
    rw [line_zero]
    exact h₀.symm.trans_lt hh.2.1
  have hend := hf.germ_along hN hg (isPreconnected_Icc.image γ ha) hs
    (mem_image_of_mem γ (left_mem_Icc.mpr ht')) (mem_image_of_mem γ (right_mem_Icc.mpr ht'))
    hstart
  rw [hdest] at hend
  exact hend.self_of_nhds

end Vacuum.Global.Ambient
