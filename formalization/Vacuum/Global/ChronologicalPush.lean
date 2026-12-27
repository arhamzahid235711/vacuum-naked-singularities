module

public import Vacuum.Global.StrictPath

/-!
# Pushing from a causal link into a strict timelike path

A strictly later test event near the second endpoint can be joined
to the first by a radial timelike curve in the small diamond. Compact
interval propagation then gives the global statement.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient
open Geometry Variation CoordinateData

variable {X I : Type*} [TopologicalSpace X] {A : Ambient X I} {i : I}
  {x y z : X} {p q : Vec} {G : (A.data i).Fan p} {h : A.SymbolsC3}
  {W : Set X} {Q : Set Vec}

theorem SymbolsC1.strict (h : A.SymbolsC1) {a : Vec}
    (hu : ∀ᶠ y in 𝓝 a, G.Tube (h.chart i) q y)
    (hp : 0 < branch (h.chart i) (A.data i).T (G.aim q) a)
    (hz : A.StrictPath ((A.base i).symm q) z) :
    A.StrictPath ((A.base i).symm a) z := by
  have hΓ : ∀ w ∈ (h.chart i).domain, (h.chart i).Γ w = (A.data i).Γ w :=
    fun _ hw => h.coefficients hw
  have hf := Fan.fixed hΓ hu
  let e := A.base i
  let f := G.points q ∘ atPoint a
  let γ := e.symm ∘ f
  have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ContinuousAt γ s ∧ ∀ᶠ t in 𝓝[>] s, A.Before (γ s) (γ t) := by
    have ha := hf.along s hs
    have hi : f s ∈ e.target := ha.inside
    have hd : HasDerivAt f (G.velocities q (s,a)) s := by
      have hh := time_derivative ha.diff
      rwa [ha.deriv.self_of_nhds] at hh
    have he : e ∘ γ =ᶠ[𝓝 s] f := by
      filter_upwards [hd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hi)] with u hu
      exact e.right_inv hu
    have hc : ContinuousAt γ s := (e.symm.continuousAt hi).comp hd.continuousAt
    refine ⟨hc,timelike_successor (i := i) hc (e.map_target hi)
      (hd.congr_of_eventuallyEq he) ?_⟩
    change (A.data i).timelike ((e ∘ γ) s) _
    rw [he.self_of_nhds]
    exact hf.timelike (h.oriented i) hp s hs
  have h₀ : γ 0 = e.symm a := congrArg e.symm hf.start
  have h₁ : γ 1 = e.symm q := congrArg e.symm hf.finish
  rw [← h₀]
  refine strict_interval zero_le_one (fun s hs => (hh s hs).1.continuousWithinAt) ?_ ?_
  · rwa [h₁]
  intro s hs
  exact (hh s (Ico_subset_Icc_self hs)).2.mono fun _ he hv => Relation.TransGen.head he hv

theorem AnchorBox.push (D : AnchorBox h i G W Q) {R : A.DiamondOrder}
    (hx : x ∈ W) (hy : y ∈ W) (hxy : R.tests x y) (hr : R.between x y ⊆ W)
    (hz : A.StrictPath y z) : A.StrictPath x z := by
  let e := A.base i
  have hT := (h.one.oriented i).time _ (e.map_source (D.chart hy))
  have hnear : ∀ᶠ q in 𝓝 (e y), A.StrictPath (e.symm q) z := by
    refine (e.symm.continuousAt (e.map_source (D.chart hy))).eventually (show ∀ᶠ u in 𝓝 (e.symm (e y)), A.StrictPath u z from ?_)
    rw [e.left_inv (D.chart hy)]
    exact StrictPath.open_left hz
  obtain ⟨q,hq,hqQ,hqz⟩ := (((D.ready _ hy).future hT).and_eventually
    ((eventually_mem_set.mpr (D.near _ hy)).and hnear)).exists
  have hp : 0 < h.one.level i G q y := branch_positive.mpr hq
  have he := hxy.2 W _ (D.localLevel hqQ) hr hp
  have hh := h.one.strict (D.tube _ hx q hqQ) (hp.trans_le he) hqz
  rwa [(A.base i).left_inv (D.chart hx)] at hh

theorem SymbolsC3.push [T2Space X] (h : A.SymbolsC3) (R : A.DiamondOrder)
    (hxy : A.Link x y) (hyz : A.StrictPath y z) : A.StrictPath x z := by
  induction hxy with
  | refl => exact hyz
  | trans _ _ h k => exact h (k hyz)
  | @segment γ s t hst hc =>
    have hh : ContinuousOn γ (Icc s t) := fun _ hu => (hc _ hu).1.continuousWithinAt
    refine strict_interval hst hh hyz ?_
    intro u hu
    obtain ⟨i,G,W,Q,hp,D⟩ := h.anchorBox (γ u)
    obtain ⟨V,ho,hv,hs,hd⟩ := R.shrink D.opened hp
    filter_upwards [Ioc_mem_nhdsGT hu.2,((hc u (Ico_subset_Icc_self hu)).1.eventually
      (ho.eventually_mem hv)).filter_mono nhdsWithin_le_nhds] with v ht hv' hpath
    have hl : A.Link (γ u) (γ v) :=
      .segment ht.1.le (fun s hs => hc s ⟨hu.1.trans hs.1,hs.2.trans ht.2⟩)
    exact D.push hp (hs hv') (R.link_tests hl) (hd _ hv _ hv') hpath

end Vacuum.Global.Ambient
