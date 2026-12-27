module

public import Vacuum.Global.OverlapUnique

/-!
# Reattaching the marked boundary

B and C are the actual spaces with marked points attached. The given
identification of neighborhoods may shrink arbitrarily along the
marking. An interior isometry compatible with this identification
extends uniquely as an open embedding over those neighborhoods.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Ambient

variable {X I Y J B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace C]

/-- A common collar of the two attached spaces. The target need
only be covered in the part where a comparison is made. -/
structure Attachment (a : X → B) (b : Y → C) (m : Set B)
    (w : OpenPartialHomeomorph B C) : Prop where
  left : IsOpenEmbedding a
  right : IsOpenEmbedding b
  decompose : ∀ p, p ∈ range a ∨ p ∈ m
  disjoint : Disjoint (range a) m
  source : m ⊆ w.source
  boundary : ∀ p ∈ m, w p ∉ range b

namespace Attachment
variable {a : X → B} {b : Y → C} {m : Set B} {w : OpenPartialHomeomorph B C}
    {M : Ambient X I} {N : Ambient Y J} {φ ψ : OpenPartialHomeomorph X Y} {F : B → C}

def Respects (a : X → B) (b : Y → C) (m : Set B) (w : OpenPartialHomeomorph B C)
    (f : X → Y) := Collared a m {x | b (f x) = w (a x)}

def Extends (a : X → B) (b : Y → C) (m : Set B) (w : OpenPartialHomeomorph B C)
    (f : X → Y) (F : B → C) := (∀ x, F (a x) = b (f x)) ∧ ∀ p ∈ m, F =ᶠ[𝓝 p] w

/-- An actual open embedding of the attached spaces. The interior
map is metric preserving C² in charts. -/
def MarkedImage (M : Ambient X I) (N : Ambient Y J) (a : X → B) (b : Y → C)
    (m : Set B) (w : OpenPartialHomeomorph B C) (F : B → C) :=
  IsOpenEmbedding F ∧ ∃ φ, M.IsometricImage N φ ∧ Extends a b m w φ F

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem Extends.respects {f : X → Y} (h : Extends a b m w f F) : Respects a b m w f := by
  intro p hp
  refine ⟨{q | F q = w q},h.2 p hp,?_⟩
  exact fun x hx => (h.1 x).symm.trans hx

variable (D : Attachment a b m w)
include D

theorem extend {f : X → Y} (hf : Respects a b m w f) : ∃ F, Extends a b m w f F := by
  classical
  let F (p : B) := if h : p ∈ range a then b (f (Classical.choose h)) else w p
  have hF (x : X) : F (a x) = b (f x) := by
    have hx : a x ∈ range a := mem_range_self _
    unfold F
    rw [dite_eq_left hx,D.left.injective (Classical.choose_spec hx)]
  refine ⟨F,hF,?_⟩
  intro p hp
  obtain ⟨U,hU,he⟩ := hf _ hp
  filter_upwards [hU] with q hq
  by_cases h : q ∈ range a
  · obtain ⟨x,rfl⟩ := h
    exact (hF x).trans (he hq)
  exact dite_eq_right h

theorem open_map {f : X → Y} (h : Extends a b m w f F) (he : IsOpenEmbedding f) :
    IsOpenEmbedding F := by
  have hmap (p : B) : map F (𝓝 p) = 𝓝 (F p) := by
    rcases D.decompose p with ⟨x,rfl⟩|hp
    · have heq : F ∘ a = b ∘ f := funext h.1
      rw [← D.left.map_nhds_eq x,map_map,heq,(D.right.comp he).map_nhds_eq,h.1]
      rfl
    have heq := h.2 p hp
    rw [map_congr heq,heq.self_of_nhds,w.map_nhds_eq (D.source hp)]
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr (fun p => (hmap p).le)) ?_
    (IsOpenMap.of_nhds_le fun p => (hmap p).ge)
  intro p q heq
  rcases D.decompose p with ⟨x,rfl⟩|hp <;> rcases D.decompose q with ⟨y,rfl⟩|hq
  · rw [h.1,h.1] at heq
    exact congrArg a (he.injective (D.right.injective heq))
  · rw [h.1,(h.2 q hq).self_of_nhds] at heq
    exact (D.boundary _ hq ⟨_,heq⟩).elim
  · rw [(h.2 p hp).self_of_nhds,h.1] at heq
    exact (D.boundary _ hp ⟨_,heq.symm⟩).elim
  rw [(h.2 p hp).self_of_nhds,(h.2 q hq).self_of_nhds] at heq
  exact w.injOn (D.source hp) (D.source hq) heq

theorem unique [T2Space X] [SecondCountableTopology X] [T2Space Y]
    (hD : N.SymbolsC1) (hp : M.PastEndpoints a m)
    {G : B → C} (hF : MarkedImage M N a b m w F) (hG : MarkedImage M N a b m w G) :
    F = G := by
  obtain ⟨_,φ,hφ,h₁⟩ := hF
  obtain ⟨_,ψ,hψ,h₂⟩ := hG
  have ha : Matches a m φ φ := by
    intro p _
    exact ⟨univ,univ_mem,fun _ _ => rfl⟩
  have hb : Matches a m φ ψ :=
    (Collared.inter h₂.respects h₁.respects).mono fun _ hx =>
      D.right.injective (hx.1.trans hx.2.symm)
  have hu := IsometricImage.unique hD hφ hψ D.left.continuous hp ha hb
  funext p
  rcases D.decompose p with ⟨x,rfl⟩|hp'
  · rw [h₁.1,h₂.1,hu]
  rw [(h₁.2 p hp').self_of_nhds,(h₂.2 p hp').self_of_nhds]

theorem universal [T2Space X] [SecondCountableTopology X] [T2Space Y]
    (hD : N.SymbolsC1) (hp : M.PastEndpoints a m)
    (hφ : M.IsometricImage N φ) (hr : Respects a b m w φ) :
    ∃! F, MarkedImage M N a b m w F := by
  obtain ⟨F,hF⟩ := D.extend hr
  have H : MarkedImage M N a b m w F :=
    ⟨D.open_map hF (φ.isOpenEmbedding hφ.full),φ,hφ,hF⟩
  exact ⟨F,H,fun _ h => D.unique hD hp h H⟩

end Attachment
end Vacuum.Global
