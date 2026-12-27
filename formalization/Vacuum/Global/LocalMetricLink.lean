module

public import Vacuum.Global.NearbyAnchors

/-!
# Local realization by an actual metric causal segment

The comparison relation may be any compact-diamond upper bound.
Testing against temporal functions on sufficiently small diamonds
identifies the smallest closed transitive order with metric links
locally.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient
open Geometry Variation CoordinateData

variable {X I : Type*} [TopologicalSpace X] {A : Ambient X I} {i : I}
    {p : Vec} {G : (A.data i).Fan p} {x y : X} {W : Set X} {Q : Set Vec}
    {h : A.SymbolsC3}

theorem AnchorBox.localLevel (D : AnchorBox h i G W Q) {q : Vec} (hq : q ∈ Q) :
    A.LocalLevel W (h.one.level i G q) := by
  have ht (x) (hx : x ∈ W) :=
    h.local_test (G := G) (q := q) (D.chart hx) (D.tube x hx q hq)
  exact ⟨D.opened,fun x hx => (ht x hx).1.continuousWithinAt,
    fun x hx hp => ((ht x hx).2 hp).1⟩

theorem AnchorBox.link (D : AnchorBox h i G W Q) {R : A.DiamondOrder}
    (hx : x ∈ W) (hy : y ∈ W) (hxy : R.tests x y) (hr : R.between x y ⊆ W) :
    A.Link x y := by
  let e := A.base i
  have hT := (h.one.oriented i).time _ (e.map_source (D.chart hy))
  have hq := ((D.ready _ hy).future hT).and_eventually (eventually_mem_set.mpr (D.near _ hy))
  have ht : ∃ᶠ q in 𝓝 (e y), (A.data i).timelike (e x) (G.aim q (e x)) := by
    apply hq.mono
    intro q hh
    have hp : 0 < h.one.level i G q y := branch_positive.mpr hh.1
    have he := hxy.2 W _ (D.localLevel hh.2) hr hp
    exact branch_positive.mp (hp.trans_le he)
  have hu := D.tube x hx (e y) (mem_of_mem_nhds (D.near y hy))
  obtain ⟨hn,hb⟩ := hu.self_of_nhds.limit ht
  have hc := h.one.causal_link hu hn hb
  rwa [(A.base i).left_inv (D.chart hx),(A.base i).left_inv (D.chart hy)] at hc

variable [T2Space X]

theorem SymbolsC3.local_metric (h : A.SymbolsC3) (R : A.DiamondOrder) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, A.OrderedByMetric x y → A.Link x y := by
  obtain ⟨i,G,W,Q,hp,D⟩ := h.anchorBox p
  obtain ⟨U,ho,hu,hs,hh⟩ := R.shrink D.opened hp
  exact ⟨U,ho,hu,fun x hx y hy hxy =>
    D.link (hs hx) (hs hy) (R.refined.metric_le hxy) (hh x hx y hy)⟩

end Vacuum.Global.Ambient
