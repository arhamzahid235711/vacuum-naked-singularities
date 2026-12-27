module

public import Vacuum.Global.OverlapSpace
public import Mathlib.Topology.Sequences

/-!
# No corresponding boundary pair implies Hausdorff gluing

This direction is required for applying local timelike exit estimates
to the auxiliary space. It is a statement about open identifications
and does not require global hyperbolicity.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y)

def overlapGraph : Set (X × Y) := {p | p.1 ∈ φ.source ∧ φ p.1 = p.2}

/-- The sequence version of the no-corresponding-boundary-points
condition in the spacelike comparison. -/
def NoBoundaryPair : Prop :=
  ∀ x ∈ frontier φ.source, ∀ y ∈ frontier φ.target, ∀ u : ℕ → X,
    (∀ n, u n ∈ φ.source) → Tendsto u atTop (𝓝 x) → Tendsto (φ ∘ u) atTop (𝓝 y) → False

theorem NoBoundaryPair.closed [T2Space X] [T2Space Y]
    [FirstCountableTopology X] [FirstCountableTopology Y]
    {φ : OpenPartialHomeomorph X Y} (h : NoBoundaryPair φ) : IsClosed (overlapGraph φ) := by
  apply closure_subset_iff_isClosed.mp
  rintro ⟨x,y⟩ hp
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hp
  rw [nhds_prod_eq] at ht
  let u := Prod.fst ∘ v
  have hx : Tendsto u atTop (𝓝 x) := ht.fst
  have hy : Tendsto (φ ∘ u) atTop (𝓝 y) :=
    ht.snd.congr' (Eventually.of_forall fun n => (hv n).2.symm)
  have hu (n : ℕ) : u n ∈ φ.source := (hv n).1
  by_cases h₁ : x ∈ φ.source
  · exact ⟨h₁,tendsto_nhds_unique ((φ.continuousAt h₁).tendsto.comp hx) hy⟩
  by_cases h₂ : y ∈ φ.target
  · have he : Tendsto u atTop (𝓝 (φ.symm y)) :=
      ((φ.symm.continuousAt h₂).tendsto.comp hy).congr'
        (Eventually.of_forall fun n => φ.left_inv (hu n))
    have hxy := tendsto_nhds_unique hx he
    exact (h₁ (hxy.symm ▸ φ.map_target h₂)).elim
  apply (h x _ y _ u hu hx hy).elim
  · rw [φ.open_source.frontier_eq]
    exact ⟨mem_closure_of_tendsto hx (Eventually.of_forall hu),h₁⟩
  · rw [φ.open_target.frontier_eq]
    exact ⟨mem_closure_of_tendsto hy (Eventually.of_forall fun n => φ.map_source (hu n)),h₂⟩

namespace OverlapSpace
variable {φ}

private def separates {Z : Type*} [TopologicalSpace Z] (a b : Z) : Prop :=
  ∃ U V : Set Z, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V

private theorem same_side {Z : Type*} [TopologicalSpace Z] {X : Type*} [TopologicalSpace X]
    [T2Space X] {f : X → Z} (hf : IsOpenEmbedding f) {x y : X} (hne : f x ≠ f y) :
    separates (f x) (f y) := by
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation (show x ≠ y from
    fun h => hne (congrArg f h))
  exact ⟨f '' U, f '' V,hf.isOpenMap _ hu,hf.isOpenMap _ hv,
    mem_image_of_mem _ hx,mem_image_of_mem _ hy,disjoint_image_of_injective hf.injective hd⟩

private theorem opposite (h : IsClosed (overlapGraph φ)) {x : X} {y : Y}
    (hne : inclX φ x ≠ ofY φ y) : separates (inclX φ x) (ofY φ y) := by
  have hv : (x,y) ∈ (overlapGraph φ)ᶜ := fun he => hne ((xy φ).mpr he)
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := isOpen_prod_iff.mp h.isOpen_compl _ _ hv
  refine ⟨inclX φ '' U,ofY φ '' V,open_X φ _ hu,open_Y φ _ hv,
    mem_image_of_mem _ hx,mem_image_of_mem _ hy,disjoint_left.mpr ?_⟩
  rintro _ ⟨x',hx',rfl⟩ ⟨y',hy',he⟩
  exact hd (show (x',y') ∈ U ×ˢ V from ⟨hx',hy'⟩) ((xy φ).mp he.symm)

theorem hausdorff [T2Space X] [T2Space Y] (h : IsClosed (overlapGraph φ)) :
    T2Space (OverlapSpace φ) := by
  rw [t2Space_iff]
  intro a b hn
  rcases cases_xy φ a with ⟨x,rfl⟩|⟨y,rfl⟩ <;>
    rcases cases_xy φ b with ⟨x',rfl⟩|⟨y',rfl⟩
  · exact same_side (embed_X φ) hn
  · exact opposite h hn
  · obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := opposite h hn.symm
    exact ⟨V,U,hv,hu,hy,hx,hd.symm⟩
  exact same_side (embed_Y φ) hn

end OverlapSpace
end Vacuum.Global
