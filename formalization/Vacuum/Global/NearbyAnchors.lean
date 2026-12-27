module

public import Vacuum.Global.CausalVariation

/-!
# Future anchors and local causal reachability near a fixed diagonal

For any sufficiently close base y, the same fan supplies terminal
events q tending to y along its future time direction. Positivity of
their temporal tests at x forces the radial geodesic from x to y
itself to be causal or constant.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry Variation CoordinateData

namespace CoordinateData.Fan
variable {D : CoordinateData} {x y p : Vec} {G : D.Fan p}

def Ready (G : D.Fan p) (y : Vec) : Prop :=
  ContinuousAt G.exp (y,0) ∧ G.exp (y,0) = y ∧
    ∀ᶠ z in 𝓝 (y,(0:Vec)), G.log (z.1,G.exp z) = z.2

theorem ready_near (G : D.Fan p) : ∀ᶠ y in 𝓝 p, G.Ready y := by
  have ht : Tendsto (fun y => (y,(0:Vec))) (𝓝 p) (𝓝 (p,(0:Vec))) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually (G.exp_regular.eventually (by norm_num)),G.exp_rest,
    ht.eventually G.log_exp.eventually_nhds] with y hr he hl
  exact ⟨hr.continuousAt,he,hl⟩

theorem Ready.future (h : G.Ready y) (ht : D.g y (D.T y) (D.T y) < 0) :
    ∃ᶠ q in 𝓝 y, D.timelike y (G.aim q y) := by
  let z (s : ℝ) : Phase := (y,s • D.T y)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (y,(0:Vec))) := by
    have hc : Continuous z := continuous_const.prodMk (continuous_id.smul continuous_const)
    exact (by simpa [z] using hc.tendsto 0 : Tendsto z (𝓝 0) (𝓝 (y,(0:Vec)))).mono_left
      nhdsWithin_le_nhds
  have he : Tendsto (G.exp ∘ z) (𝓝[>] 0) (𝓝 y) := by
    simpa only [h.2.1] using h.1.tendsto.comp hz
  intro hn
  obtain ⟨s,hs,hlog,hno⟩ := (eventually_mem_nhdsWithin.and
    ((hz.eventually h.2.2).and (he.eventually hn))).exists
  apply hno
  rw [show G.aim ((G.exp ∘ z) s) y = s • D.T y from hlog]
  exact timelike_smul (D := D) (x := y) (u := D.T y) ⟨ht,ht⟩ hs

theorem Tube.limit {M : Lorentz} (h : G.Tube M y x)
    (hp : ∃ᶠ q in 𝓝 y, D.timelike x (G.aim q x)) :
    D.g x (G.aim y x) (G.aim y x) ≤ 0 ∧ D.g x (D.T x) (G.aim y x) ≤ 0 := by
  have hc : ContinuousAt (fun q => G.aim q x) y :=
    h.smooth.continuousAt.comp (f := fun q => (x,q)) (continuousAt_const.prodMk continuousAt_id)
  have h₁ : ContinuousAt (fun q => D.g x (G.aim q x) (G.aim q x)) y :=
    ((D.g x).continuous.continuousAt.comp hc).clm_apply hc
  have h₂ : ContinuousAt (fun q => D.g x (D.T x) (G.aim q x)) y :=
    (D.g x (D.T x)).continuous.continuousAt.comp hc
  exact ⟨isClosed_Iic.mem_of_frequently_of_tendsto (hp.mono fun _ hh => hh.1.le) h₁,
    isClosed_Iic.mem_of_frequently_of_tendsto (hp.mono fun _ hh => hh.2.le) h₂⟩

end CoordinateData.Fan

namespace Ambient
variable {X I : Type*} [TopologicalSpace X] {A : Ambient X I} {i : I}
    {p : Vec} {G : (A.data i).Fan p} {x y : X} {W : Set X}

structure AnchorBox (h : A.SymbolsC3) (i : I) {p : Vec}
    (G : (A.data i).Fan p) (W : Set X) (Q : Set Vec) : Prop where
  opened : IsOpen W
  chart : W ⊆ (A.base i).source
  near : ∀ y ∈ W, Q ∈ 𝓝 (A.base i y)
  ready : ∀ y ∈ W, G.Ready (A.base i y)
  tube : ∀ x ∈ W, ∀ q ∈ Q, ∀ᶠ z in 𝓝 (A.base i x), G.Tube (h.one.chart i) q z

theorem SymbolsC3.anchorBox (h : A.SymbolsC3) (x : X) :
    ∃ i, ∃ G : (A.data i).Fan (A.base i x), ∃ W Q, x ∈ W ∧ AnchorBox h i G W Q := by
  obtain ⟨i,hi⟩ := A.cover x
  let e := A.base i
  let p := e x
  have hp : p ∈ e.target := e.map_source hi
  obtain ⟨G⟩ := fan_exists (h i _ hp)
  obtain ⟨U,hU,Q,hQ,hg⟩ := mem_nhds_prod_iff.mp
    (G.tube_near (M := h.one.chart i) hp)
  have hr : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ interior U ∧ e y ∈ interior Q ∧
      G.Ready (e y) :=
    (e.open_source.eventually_mem hi).and ((e.continuousAt hi).eventually
      (((eventually_mem_set.mpr (interior_mem_nhds.mpr hU)).and
        ((eventually_mem_set.mpr (interior_mem_nhds.mpr hQ)).and G.ready_near))))
  obtain ⟨W,hs,ho,hx⟩ := mem_nhds_iff.mp hr
  refine ⟨i,G,W,Q,hx,ho,fun _ hy => (hs hy).1,
    fun _ hy => mem_interior_iff_mem_nhds.mp (hs hy).2.2.1,fun _ hy => (hs hy).2.2.2,?_⟩
  intro y hy q hq
  filter_upwards [mem_interior_iff_mem_nhds.mp (hs hy).2.1] with z hz
  exact hg (show (z,q) ∈ U ×ˢ Q from ⟨hz,hq⟩)

end Ambient
end Vacuum.Global
