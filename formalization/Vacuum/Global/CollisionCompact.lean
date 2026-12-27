module

public import Vacuum.Global.CollisionStep

/-!
# Compactness of distinct equal-image pairs

The product of two pasts can approach the marking. A common collar
precludes any distinct pair there. Local injectivity is required but
global injectivity is deduced later.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {X I Y J B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace C]

def collisions (F : B → C) : Set (B × B) :=
  {p | F p.1 = F p.2 ∧ p.1 ≠ p.2}

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem collisions.closed [T2Space C] {F : B → C} (hc : Continuous F)
    (hi : ∀ p, ∃ U ∈ 𝓝 p, InjOn F U) : IsClosed (collisions F) := by
  rw [isClosed_iff_frequently]
  rintro ⟨p,q⟩ hp
  have he : F p = F q := tendsto_nhds_unique_of_frequently_eq
    ((hc.comp continuous_fst).continuousAt (x := (p,q))).tendsto
    ((hc.comp continuous_snd).continuousAt (x := (p,q))).tendsto
    (hp.mono (fun _ h => h.1))
  refine ⟨he,?_⟩
  change p ≠ q
  rintro rfl
  obtain ⟨U,hU,hf⟩ := hi p
  obtain ⟨z,hz,hzu⟩ := (hp.and_eventually (eventually_mem_set.mpr (prod_mem_nhds hU hU))).exists
  exact hz.2 (hf hzu.1 hzu.2 hz.1)

namespace Attachment
variable {a : X → B} {b : Y → C} {m : Set B} {w : OpenPartialHomeomorph B C}
    {M : Ambient X I} {N : Ambient Y J} {f : X → Y} {F : B → C}

def distinctFirst (a : X → B) (f : X → Y) (K L : Set B) : Set X :=
  {x | a x ∈ K ∧ ∃ z, a z ∈ L ∧ x ≠ z ∧ f x = f z}

variable (D : Attachment a b m w) (he : Extends a b m w f F)
include D he

theorem local_injection (hf : M.LocalMapOn N f univ) :
    Continuous F ∧ ∀ p, ∃ U ∈ 𝓝 p, InjOn F U := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro p
    rcases D.decompose p with ⟨x,rfl⟩|hp
    · apply D.left.continuousAt_iff.mp
      rw [show F ∘ a = b ∘ f from funext he.1]
      exact D.right.continuous.continuousAt.comp (hf.continuousAt (mem_univ x))
    exact (w.continuousAt (D.source hp)).congr_of_eventuallyEq (he.2 p hp)
  intro p
  rcases D.decompose p with ⟨x,rfl⟩|hp
  · obtain ⟨U,hU,hi⟩ := hf.inj_near (mem_univ x)
    refine ⟨a '' U,D.left.isOpenMap.image_mem_nhds hU,?_⟩
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ h
    rw [he.1,he.1] at h
    exact congrArg a (hi hy hz (D.right.injective h))
  refine ⟨{q | F q = w q} ∩ w.source,inter_mem (he.2 p hp)
    (w.open_source.mem_nhds (D.source hp)),?_⟩
  intro q hq z hz h
  exact w.injOn hq.2 hz.2 (hq.1.symm.trans (h.trans hz.1))

theorem distinct_interior {p q : B} (h : (p,q) ∈ collisions F) :
    ∃ x z, a x = p ∧ a z = q ∧ x ≠ z ∧ f x = f z := by
  obtain ⟨h₁,h₂⟩ := h
  change F p = F q at h₁
  change p ≠ q at h₂
  rcases D.decompose p with ⟨x,rfl⟩|hp <;> rcases D.decompose q with ⟨z,rfl⟩|hq
  · rw [he.1,he.1] at h₁
    exact ⟨x,z,rfl,rfl,fun e => h₂ (congrArg a e),D.right.injective h₁⟩
  · rw [he.1,(he.2 q hq).self_of_nhds] at h₁
    exact (D.boundary _ hq ⟨_,h₁⟩).elim
  · rw [(he.2 p hp).self_of_nhds,he.1] at h₁
    exact (D.boundary _ hp ⟨_,h₁.symm⟩).elim
  rw [(he.2 p hp).self_of_nhds,(he.2 q hq).self_of_nhds] at h₁
  exact (h₂ (w.injOn (D.source hp) (D.source hq) h₁)).elim

theorem compact_distinct [T2Space C] (hf : M.LocalMapOn N f univ)
    {K L : Set B} (hk : IsCompact K) (hl : IsCompact L) :
    IsCompact (distinctFirst a f K L) := by
  obtain ⟨hc,hi⟩ := D.local_injection he hf
  have hcl := (hk.prod hl).inter_right (collisions.closed hc hi)
  have hset : a '' distinctFirst a f K L =
      Prod.fst '' ((K ×ˢ L) ∩ collisions F) := by
    ext p
    constructor
    · rintro ⟨x,⟨hx,z,hz,hne,heq⟩,rfl⟩
      refine ⟨(a x,a z),⟨⟨hx,hz⟩,?_,fun h => hne (D.left.injective h)⟩,rfl⟩
      change F (a x) = F (a z)
      rw [he.1,he.1,heq]
    rintro ⟨⟨p,q⟩,⟨⟨hp,hq⟩,hh⟩,rfl⟩
    obtain ⟨x,z,rfl,rfl,hne,heq⟩ := D.distinct_interior he hh
    exact ⟨x,⟨hp,z,hq,hne,heq⟩,rfl⟩
  rw [D.left.isEmbedding.isCompact_iff,hset]
  exact hcl.image continuous_fst

end Attachment
end Vacuum.Global
