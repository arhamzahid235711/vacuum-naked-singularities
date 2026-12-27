module

public import Vacuum.Global.CollisionCompact

/-!
# Global injectivity from compact attached pasts and a collar

No geodesic lifting or connectedness of single sheets is required.
Two different preimages would lead to an earlier pair than a minimum
on their attached pasts.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {X I Y J B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace C]

/-- Compact minimality and compact attached regions stable under
taking causal predecessors. The regions may be chosen separately at
each event. -/
structure Ambient.Histories (M : Ambient X I) (a : X → B) : Prop where
  minimum : ∀ {K : Set X}, IsCompact K → K.Nonempty →
    ∃ x ∈ K, ∀ z ∈ K, M.Link z x → z = x
  past : ∀ y, ∃ K : Set B, IsCompact K ∧ a y ∈ K ∧
    ∀ x z, a z ∈ K → M.Link x z → a x ∈ K

variable {a : X → B} {b : Y → C} {m : Set B} {w : OpenPartialHomeomorph B C}
    {M : Ambient X I} {N : Ambient Y J} {f : X → Y}

namespace Attachment

theorem injective [T2Space X] [T2Space C] (D : Attachment a b m w)
    (H : M.Histories a) (hf : M.LocalMapOn N f univ) (hr : Respects a b m w f) :
    Function.Injective f := by
  obtain ⟨F,hF⟩ := D.extend hr
  intro x z heq
  by_contra hne
  obtain ⟨K,hK,hx,h₁⟩ := H.past x
  obtain ⟨L,hL,hz,h₂⟩ := H.past z
  have hn : (distinctFirst a f K L).Nonempty := ⟨x,hx,z,hz,hne,heq⟩
  obtain ⟨p,⟨hp,q,hq,hpq,he⟩,hmin⟩ :=
    H.minimum (D.compact_distinct hF hf hK hL) hn
  obtain ⟨p',q',hpp,hqq,hne',hneq,he'⟩ :=
    hf.earlier_pair (mem_univ p) (mem_univ q) hpq he
  have hm : p' ∈ distinctFirst a f K L :=
    ⟨h₁ _ _ hp hpp,q',h₂ _ _ hq hqq,hneq,he'⟩
  exact hne' (hmin p' hm hpp)

theorem of_total [T2Space X] [T2Space C] [T2Space Y] [SecondCountableTopology X]
    [Nonempty X] (D : Attachment a b m w) (H : M.Histories a)
    (hf : M.LocalMapOn N f univ) (hr : Respects a b m w f)
    (hD : N.SymbolsC1) (hp : M.PastEndpoints a m) :
    ∃! F, MarkedImage M N a b m w F := by
  obtain ⟨e,he,hval⟩ := hf.of_injective (D.injective H hf hr)
  exact D.universal hD hp he (by rw [hval]; exact hr)

end Attachment

namespace Ambient
variable {R : X → X → Prop}

/-- Closed causal pasts and compact containment with the marking
attached give the needed compact stable sets. -/
theorem histories_of_containment [T2Space B] (M : Ambient X I) (ha : IsEmbedding a)
    (hR : ∀ x y, M.Link x y → R x y) (htr : ∀ x y z, R x y → R y z → R x z)
    (hc : ∀ y, IsClosed {x | R x y})
    (hk : ∀ y, ∃ K : Set B, IsCompact K ∧ ∀ x, R x y → a x ∈ K)
    (hmin : ∀ {K : Set X}, IsCompact K → K.Nonempty →
      ∃ x ∈ K, ∀ z ∈ K, R z x → z = x) :
    M.Histories a := by
  refine ⟨?_,?_⟩
  · intro K hK hn
    obtain ⟨x,hx,hs⟩ := hmin hK hn
    exact ⟨x,hx,fun z hz h => hs z hz (hR _ _ h)⟩
  intro y
  obtain ⟨K,hK,hs⟩ := hk y
  let P := {x | R x y}
  have hp : a '' P ⊆ K := image_subset_iff.mpr fun x hx => hs x hx
  have hclosed : a ⁻¹' closure (a '' P) = P := by
    rw [← ha.isInducing.closure_eq_preimage_closure_image, (hc y).closure_eq]
  refine ⟨closure (a '' P),hK.closure.of_isClosed_subset isClosed_closure (closure_mono hp),
    subset_closure (mem_image_of_mem a (hR _ _ (.refl _))),?_⟩
  intro x z hz hx
  have hz' : z ∈ P := hclosed ▸ (show z ∈ a ⁻¹' closure (a '' P) from hz)
  exact subset_closure (mem_image_of_mem a (htr _ _ _ (hR _ _ hx) hz'))

end Ambient
end Vacuum.Global
