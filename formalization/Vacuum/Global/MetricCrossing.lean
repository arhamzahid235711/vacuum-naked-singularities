module

public import Vacuum.Global.MetricOrder

/-!
# A compact crossing property for the smaller causal order

Adjoin the requirement to meet a fixed compact frontier to the
definition of the order. It is a closed transitive requirement and it
holds for each metric causal segment, so it holds for all ordered pairs.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] {M : Ambient X I} {L : Set X} {x y : X}

def Crosses (M : Ambient X I) (L : Set X) (x y : X) : Prop :=
  M.OrderedByMetric x y ∧
    (x ∈ L ∨ y ∉ interior L ∨
      ∃ z ∈ frontier L, M.OrderedByMetric x z ∧ M.OrderedByMetric z y)

theorem Crosses.trans {z : X} (h : M.Crosses L x y) (k : M.Crosses L y z) :
    M.Crosses L x z := by
  refine ⟨h.1.trans k.1,?_⟩
  rcases h.2 with hx|hy|⟨u,hu,hx,hy⟩
  · exact .inl hx
  · rcases k.2 with hy'|hz|⟨u,hu,hy',hz⟩
    · exact .inr (.inr ⟨y,⟨subset_closure hy',hy⟩,h.1,k.1⟩)
    · exact .inr (.inl hz)
    exact .inr (.inr ⟨u,hu,h.1.trans hy',hz⟩)
  exact .inr (.inr ⟨u,hu,hx,hy.trans k.1⟩)

theorem Crosses.closed [T2Space X] (M : Ambient X I) (hL : IsCompact L) :
    IsClosed {p : X × X | M.Crosses L p.1 p.2} := by
  have hK := hL.of_isClosed_subset isClosed_frontier hL.isClosed.frontier_subset
  let : CompactSpace (frontier L) := isCompact_iff_compactSpace.mp hK
  change IsClosed ({p : X × X | M.OrderedByMetric p.1 p.2} ∩
    (Prod.fst ⁻¹' L ∪ (Prod.snd ⁻¹' (interior L)ᶜ ∪ {p : X × X |
      ∃ z ∈ frontier L, M.OrderedByMetric p.1 z ∧ M.OrderedByMetric z p.2})))
  refine (OrderedByMetric.closed M).inter
    ((hL.isClosed.preimage continuous_fst).union
      ((isOpen_interior.isClosed_compl.preimage continuous_snd).union ?_))
  let S := {p : (X × X) × frontier L |
    M.OrderedByMetric p.1.1 p.2 ∧ M.OrderedByMetric p.2 p.1.2}
  have hc : IsClosed S :=
    ((OrderedByMetric.closed M).preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))).inter
      ((OrderedByMetric.closed M).preimage ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)))
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext p
  constructor
  · rintro ⟨u,hu,h₁,h₂⟩
    exact ⟨(p,⟨u,hu⟩),⟨h₁,h₂⟩,rfl⟩
  rintro ⟨⟨p,⟨u,hu⟩⟩,⟨h₁,h₂⟩,rfl⟩
  exact ⟨u,hu,h₁,h₂⟩

theorem Crosses.arc (hL : IsClosed L) {γ : ℝ → X} {s t : ℝ}
    (hst : s ≤ t) (hc : ∀ u ∈ Icc s t, M.CausalAt γ u) :
    M.Crosses L (γ s) (γ t) := by
  refine ⟨.link (.segment hst hc),?_⟩
  by_cases h : γ s ∈ L
  · exact .inl h
  right
  by_cases k : γ t ∈ interior L
  · right
    have hg : ContinuousOn γ (Icc s t) := fun _ hu => (hc _ hu).1.continuousWithinAt
    have hp := isPreconnected_Icc.image γ hg
    by_contra hn
    have hsub : γ '' Icc s t ⊆ interior L ∪ Lᶜ := by
      rintro _ ⟨v,hv,rfl⟩
      by_cases hvL : γ v ∈ L
      · left
        by_contra hvi
        exact hn ⟨γ v,⟨subset_closure hvL,hvi⟩,
          .link (.segment hv.1 fun u hu => hc u ⟨hu.1,hu.2.trans hv.2⟩),
          .link (.segment hv.2 fun u hu => hc u ⟨hv.1.trans hu.1,hu.2⟩)⟩
      exact .inr hvL
    have hd : Disjoint (interior L) Lᶜ :=
      disjoint_left.mpr fun _ h₁ h₂ => h₂ (interior_subset h₁)
    rcases hp.subset_or_subset isOpen_interior hL.isOpen_compl hd hsub with h₁|h₂
    · exact h (interior_subset (h₁ (mem_image_of_mem _ (left_mem_Icc.mpr hst))))
    exact h₂ (mem_image_of_mem _ (right_mem_Icc.mpr hst)) (interior_subset k)
  exact .inl k

theorem OrderedByMetric.frontier_point [T2Space X] (h : M.OrderedByMetric x y)
    (hL : IsCompact L) (hx : x ∉ L) (hy : y ∈ interior L) :
    ∃ z ∈ frontier L, M.OrderedByMetric x z ∧ M.OrderedByMetric z y := by
  have ht : M.CausalTest (M.Crosses L) := by
    apply CausalTest.of_segments (Crosses.closed M hL) (fun u v => u.trans v)
    · intro z
      refine ⟨.link (.refl _),?_⟩
      by_cases hz : z ∈ L
      · exact .inl hz
      exact .inr (.inl fun hzi => hz (interior_subset hzi))
    exact Crosses.arc hL.isClosed
  exact ((h _ ht).2.resolve_left hx).resolve_left (not_not.mpr hy)

end Vacuum.Global.Ambient
