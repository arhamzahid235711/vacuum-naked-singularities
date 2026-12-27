module

public import Vacuum.Global.FutureVariation

/-!
# Geometric supporting levels from regular metric charts

Only the germ of the two-endpoint exponential fan at the diagonal is
used. The open test neighborhood is fixed before selecting the future
anchor from a sequence arbitrarily close to the event.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient
open Geometry Variation CoordinateData

variable {X I : Type*} [TopologicalSpace X] {A : Ambient X I} {i : I}
  {r : X} {p q : Vec} {G : (A.data i).Fan p}

def SymbolsC1.level (h : A.SymbolsC1) (i : I) {p : Vec}
    (G : (A.data i).Fan p) (q : Vec) :=
  branch (h.chart i) (A.data i).T (G.aim q) ∘ A.base i

theorem SymbolsC3.local_test (h : A.SymbolsC3) (hr : r ∈ (A.base i).source)
    (hs : ∀ᶠ x in 𝓝 (A.base i r), G.Tube (h.one.chart i) q x) :
    ContinuousAt (h.one.level i G q) r ∧
      (0 < h.one.level i G q r → A.Decreasing (h.one.level i G q) r ∧
        A.Link r ((A.base i).symm q)) := by
  let e := A.base i
  let M := h.one.chart i
  let x := e r
  let v := G.aim q
  have hx : x ∈ e.target := e.map_source hr
  have hv : ContDiffAt ℝ 3 v x := hs.self_of_nhds.aim_c3
  have hc := branch_cont (h.one.oriented i) hx hv.continuousAt
  refine ⟨hc.comp (e.continuousAt hr),?_⟩
  intro hp
  have ht : (A.data i).timelike x (v x) := branch_positive.mp hp
  have he : h.one.level i G q ∘ e.symm =ᶠ[𝓝 x] separation M v := by
    have hg := branch_germ (h.one.oriented i) hx hv.continuousAt hp
    filter_upwards [hg,e.open_target.eventually_mem hx] with y hy hy'
    change branch M (A.data i).T v (e (e.symm y)) = _
    rw [e.right_inv hy']
    exact hy
  have hΓ : ∀ z ∈ M.domain, M.Γ z = (A.data i).Γ z := fun _ hz => h.one.coefficients hz
  have hsep : ContDiffAt ℝ 3 (separation M v) x :=
    (((h.metric hx).clm_apply hv).clm_apply hv).neg
  refine ⟨⟨i,hr,hsep.congr_of_eventuallyEq he,_,timelike_smul ht (by norm_num : (0:ℝ) < 2),?_⟩,?_⟩
  · intro w
    rw [he.fderiv_eq]
    exact Fan.first hΓ hs w
  have hl := h.one.link (Fan.fixed hΓ hs) hp
  rwa [(A.base i).left_inv hr] at hl

theorem SymbolsC3.pastLevels (h : A.SymbolsC3) : A.PastLevels := by
  intro r
  obtain ⟨i,hi⟩ := A.cover r
  let e := A.base i
  let p := e r
  let M := h.one.chart i
  let T := (A.data i).T
  have hp : p ∈ e.target := e.map_source hi
  obtain ⟨G⟩ := fan_exists (h i _ hp)
  obtain ⟨U,hU,V,hV,hg⟩ := mem_nhds_prod_iff.mp (G.tube_near (M := M) hp)
  have hr : e.source ∩ e ⁻¹' interior U ∈ 𝓝 r :=
    inter_mem (e.open_source.mem_nhds hi)
      ((e.continuousAt hi).preimage_mem_nhds (interior_mem_nhds.mpr hU))
  obtain ⟨W,hs,hW,hr⟩ := mem_nhds_iff.mp hr
  refine ⟨W,hW,hr,?_⟩
  let z (s : ℝ) : Phase := (p,s • T p)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (p,(0:Vec))) := by
    have hc : Continuous z := continuous_const.prodMk (continuous_id.smul continuous_const)
    exact (by simpa [z] using hc.tendsto 0 : Tendsto z (𝓝 0) (𝓝 (p,(0:Vec)))).mono_left
      nhdsWithin_le_nhds
  have ht : Tendsto (G.exp ∘ z) (𝓝[>] 0) (𝓝 p) := by
    simpa only [G.exp_rest.self_of_nhds] using G.exp_regular.continuousAt.tendsto.comp hz
  have he : Tendsto (e.symm ∘ G.exp ∘ z) (𝓝[>] 0) (𝓝 r) := by
    simpa only [p,e.left_inv hi] using (e.symm.continuousAt hp).tendsto.comp ht
  intro hn
  obtain ⟨s,hs',hq,hlog,hno⟩ := (eventually_mem_nhdsWithin.and
    ((ht.eventually (eventually_mem_set.mpr hV)).and
      ((hz.eventually G.log_exp).and (he.eventually hn)))).exists
  let q := G.exp (z s)
  have htest (x) (hx : x ∈ W) :=
    h.local_test (G := G) (q := q) (hs hx).1
      (show ∀ᶠ y in 𝓝 (e x), G.Tube M q y from
        (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp (hs hx).2)).mono
          fun y hy => hg (show (y,q) ∈ U ×ˢ V from ⟨hy,hq⟩))
  apply hno
  refine ⟨h.one.level i G q,⟨hW,fun x hx => (htest x hx).1.continuousWithinAt,
    fun x hx hpos => ((htest x hx).2 hpos).1⟩,?_,fun x hx hpos => ((htest x hx).2 hpos).2⟩
  have hu := (h.one.oriented i).time p hp
  change 0 < branch M T (G.aim q) p
  rw [branch_positive,show G.aim q p = s • T p from hlog]
  exact timelike_smul (D := A.data i) (x := p) (u := T p) ⟨hu,hu⟩ hs'

end Vacuum.Global.Ambient
