module

public import Vacuum.Global.MarkedComparison

/-!
# The smallest closed transitive relation containing metric causal links

A competitor's global causal relation is used as a compact bound and
may be wider. The smaller relation satisfies all continuous comparisons
that can be tested directly on chartwise causal segments.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X]

structure CausalTest (M : Ambient X I) (P : X → X → Prop) : Prop where
  closed : IsClosed {p : X × X | P p.1 p.2}
  trans : ∀ {x y z}, P x y → P y z → P x z
  link : ∀ {x y}, M.Link x y → P x y

def OrderedByMetric (M : Ambient X I) (x y : X) : Prop :=
  ∀ P, M.CausalTest P → P x y

variable {M : Ambient X I} {x y z : X}

theorem OrderedByMetric.trans (h : M.OrderedByMetric x y) (k : M.OrderedByMetric y z) :
    M.OrderedByMetric x z :=
  fun _ hp => hp.trans (h _ hp) (k _ hp)

theorem OrderedByMetric.link (h : M.Link x y) : M.OrderedByMetric x y :=
  fun _ hp => hp.link h

theorem OrderedByMetric.closed (M : Ambient X I) :
    IsClosed {q : X × X | M.OrderedByMetric q.1 q.2} := by
  apply isClosed_iff_frequently.mpr
  intro p h P hp
  exact hp.closed.mem_of_frequently_of_tendsto (h.mono (fun _ hq => hq P hp)) tendsto_id

theorem CausalTest.of_segments {P : X → X → Prop}
    (hc : IsClosed {p : X × X | P p.1 p.2})
    (ht : ∀ {x y z}, P x y → P y z → P x z)
    (hr : ∀ x, P x x)
    (hs : ∀ {γ : ℝ → X} {s t : ℝ}, s ≤ t → (∀ u ∈ Icc s t, M.CausalAt γ u) →
      P (γ s) (γ t)) : M.CausalTest P := by
  refine ⟨hc,ht,?_⟩
  intro x y h
  induction h with
  | refl => exact hr _
  | segment hst h => exact hs hst h
  | trans _ _ h k => exact ht h k

theorem CausalTest.monotone {f : X → ℝ}
    (hc : Continuous f)
    (hs : ∀ {γ : ℝ → X} {s t : ℝ}, s ≤ t → (∀ u ∈ Icc s t, M.CausalAt γ u) →
      f (γ s) ≤ f (γ t)) : M.CausalTest fun x y => f x ≤ f y :=
  .of_segments (isClosed_le (hc.comp continuous_fst) (hc.comp continuous_snd))
    (fun a b => le_trans a b) (fun _ => le_rfl) hs

namespace DiamondOrder
variable [T2Space X] (R : M.DiamondOrder)

theorem test : M.CausalTest R.rel := ⟨R.closed,R.trans,R.contains⟩

theorem metric_le (h : M.OrderedByMetric x y) : R.rel x y := h _ R.test

def metric : M.DiamondOrder where
  rel := M.OrderedByMetric
  contains := OrderedByMetric.link
  trans := fun h k => h.trans k
  antisymm := fun h k => R.antisymm (R.metric_le h) (R.metric_le k)
  compact := by
    intro x y
    have hx := (OrderedByMetric.closed M).preimage (continuous_const (y := x) |>.prodMk continuous_id)
    have hy := (OrderedByMetric.closed M).preimage (continuous_id.prodMk (continuous_const (y := y)))
    exact (R.compact x y).of_isClosed_subset (hx.inter hy)
      (fun _ h => ⟨R.metric_le h.1,R.metric_le h.2⟩)

end DiamondOrder
end Vacuum.Global.Ambient
