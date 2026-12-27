module

public import Vacuum.Band.Constraint

/-!
# Uniform optical topology from finitely many local crossing bounds
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Band

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {K : Set X} {A B L σ : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
    {f g : ℝ × X → E} {F G : ι → ℝ × X → E} {u : ℝ × X → V} {U : ι → ℝ × X → V}

open MeasureTheory Optical
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

variable {R : ℝ}

theorem PowerBound.enlarge (h : PowerBound K A L σ c f) (ha : A ≤ B) (hl : L ≤ R) :
    PowerBound K B R σ c f :=
  ⟨h.convex,h.nonneg.trans ha,h.lip.trans hl,h.pos,h.subunit,
    fun x hx y hy => (h.graph x hx y hy).trans (mul_le_mul_of_nonneg_right hl dist_nonneg),
    h.cont,h.classical,fun z hz hn => (h.bound z hz hn).trans
      (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg dist_nonneg _))⟩

theorem Profiles.enlarge {F : ι → ℝ × X → Profile} {f : ℝ × X → Profile}
    (h : Profiles l K A L σ d c F f) (ha : A ≤ B) (hl : L ≤ R) :
    Profiles l K B R σ d c F f := by
  have q := h.estimates
  have hg := q.gradient
  exact ⟨⟨q.cut,q.cuts,q.ref,q.smooth,q.values,hg.compact,hg.ref.enlarge ha hl,
    hg.app.mono fun _ hi => hi.enlarge ha hl,hg.smooth,hg.shift,hg.off,hg.derivative⟩,
    h.normalized,h.members⟩

variable {J : Type*} [Finite J] {F : ι → J → ℝ × X → Profile} {f : J → ℝ × X → Profile}
  {c : J → X → ℝ} {d : ι → J → X → ℝ}

theorem finite_charts
    (h : ∀ j, ∃ A L, Profiles l K A L σ (fun i => d i j) (c j) (fun i => F i j) (f j)) :
    ∃ A L, Cover l K A L σ d c F f := by
  choose A L hG using h
  obtain ⟨B,hB⟩ := (finite_range A).bddAbove
  obtain ⟨R,hR⟩ := (finite_range L).bddAbove
  exact ⟨B,R,fun j => (hG j).enlarge (hB (mem_range_self _)) (hR (mem_range_self _))⟩


variable [TopologicalSpace J] [DiscreteTopology J] [Nonempty J] [NeBot l]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [ν.IsAddHaarMeasure] [SFinite ν]
    [CompactSpace ↥K] [Nonempty ↥K]

theorem finite_optics
    (h : ∀ j, ∃ A L, Profiles l K A L σ (fun i => d i j) (c j) (fun i => F i j) (f j))
    (he : ∀ ξ, ∃ t : ℝ, ∀ s, 0 < s → s ≠ t → (rays K f ξ).ConstraintAt s) :
    (∀ j, ChartConclusions l ν K σ (fun i => F i j) (f j)) ∧
    ∃ (ha : ∀ i, Family (rays K (F i))) (hr : Family (rays K f)),
      AffineConclusions l (fun i => rays K (F i)) (rays K f) ha hr := by
  obtain ⟨_,_,hc⟩ := finite_charts h
  obtain ⟨hx,hy⟩ := marked_constraint (ν := ν) hc he
  exact ⟨hx,hc.families,hc.family,hy⟩

end Vacuum.Band
