module

public import Vacuum.Global.LocalMetricLink

/-!
# The physical piecewise causal order is closed and has compact diamonds

Inside any compact diamond minimize the closure of the set of
unreachable events. A small compact neighborhood around this minimum
has a reachable frontier below every nearby event, by closedness of
the order. Local metric realization then contradicts minimality.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] [T2Space X]
    {M : Ambient X I} {x y : X}

theorem SymbolsC3.link_of_metric (h : M.SymbolsC3) (R : M.DiamondOrder)
    (hxy : M.OrderedByMetric x y) : M.Link x y := by
  let : WeaklyLocallyCompactSpace X := M.local_compact
  let B := {p : X | M.OrderedByMetric x p ∧ M.OrderedByMetric p y ∧ ¬ M.Link x p}
  by_contra hn
  have hy : y ∈ B := ⟨hxy,.link (.refl _),hn⟩
  have hk := R.metric.compact x y
  have hc : IsCompact (closure B) := hk.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ h => ⟨h.1,h.2.1⟩) hk.isClosed)
  obtain ⟨p,hp,hm⟩ := R.metric.minimum hc ⟨y,subset_closure hy⟩
  obtain ⟨U,ho,hU,hl⟩ := h.local_metric R p
  have hfreq := mem_closure_iff_frequently.mp hp
  have hx : x ∉ U := by
    intro hu
    obtain ⟨z,hz,hz'⟩ := (hfreq.and_eventually (ho.eventually_mem hU)).exists
    exact hz.2.2 (hl x hu z hz' hz.1)
  obtain ⟨L,hL,hpL,hsub⟩ := exists_compact_subset ho hU
  have hf := hc.inter_right (isClosed_frontier (s := L))
  have hd : (closure B ∩ frontier L) ×ˢ {p} ⊆ {q : X × X | M.OrderedByMetric q.1 q.2}ᶜ := by
    rintro ⟨z,u⟩ ⟨⟨hz,hz'⟩,hu⟩ hzu
    change u = p at hu
    subst u
    have he := hm z hz hzu
    exact hz'.2 (he.symm ▸ hpL)
  obtain ⟨V,W,_,hw,hv,hw',ht⟩ := generalized_tube_lemma hf isCompact_singleton
    (OrderedByMetric.closed M).isOpen_compl hd
  obtain ⟨q,hq,hqL,hqW⟩ := (hfreq.and_eventually ((isOpen_interior.eventually_mem hpL).and
    (hw.eventually_mem (hw' (mem_singleton _))))).exists
  obtain ⟨z,hz,hxz,hzq⟩ := hq.1.frontier_point hL (fun h => hx (hsub h)) hqL
  have hlink := hl z (hsub (hL.isClosed.frontier_subset hz)) q (hsub (interior_subset hqL)) hzq
  have hb : z ∈ B := ⟨hxz,hzq.trans hq.2.1,fun h => hq.2.2 (h.trans hlink)⟩
  exact ht (show (z,q) ∈ V ×ˢ W from ⟨hv ⟨subset_closure hb,hz⟩,hqW⟩) hzq

theorem SymbolsC3.metric_iff_link (h : M.SymbolsC3) (R : M.DiamondOrder) :
    M.OrderedByMetric x y ↔ M.Link x y :=
  ⟨h.link_of_metric R,OrderedByMetric.link⟩

theorem SymbolsC3.link_closed (h : M.SymbolsC3) (R : M.DiamondOrder) :
    IsClosed {p : X × X | M.Link p.1 p.2} := by
  simp_rw [← h.metric_iff_link R]
  exact OrderedByMetric.closed M

theorem SymbolsC3.link_compact (h : M.SymbolsC3) (R : M.DiamondOrder) (x y : X) :
    IsCompact {p | M.Link x p ∧ M.Link p y} := by
  simp_rw [← h.metric_iff_link R]
  exact R.metric.compact x y

/-- Existence of any compact-diamond causal order suffices for the
physical order defined by the metric links. -/
def SymbolsC3.causal (h : M.SymbolsC3) (R : M.DiamondOrder) : M.DiamondOrder where
  rel := M.Link
  contains := id
  trans := Link.trans
  antisymm := fun h k => R.antisymm (R.contains h) (R.contains k)
  compact := h.link_compact R

end Vacuum.Global.Ambient
