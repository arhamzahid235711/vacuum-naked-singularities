module

public import Vacuum.Global.CollarBox

/-!
# Shrinking an arbitrary cone neighborhood to an open past collar

Every marked point has a compact past trap. The crops taken in
different boxes need not match on overlaps.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B]

def HasBoxes (M : Ambient X I) (a : X → B) (m : Set B) :=
  ∀ p ∈ m, Nonempty (M.CollarBox a p)

namespace HasBoxes

variable {M : Ambient X I} {a : X → B} {m : Set B} (H : M.HasBoxes a m)
include H

theorem local_compact (ha : IsOpenEmbedding a) (hd : ∀ q, q ∈ range a ∨ q ∈ m) :
    WeaklyLocallyCompactSpace B := by
  constructor
  intro q
  rcases hd q with ⟨x,rfl⟩|hq
  · let : WeaklyLocallyCompactSpace X := M.local_compact
    obtain ⟨K,hK,hk⟩ := exists_compact_mem_nhds x
    exact ⟨a '' K,hK.image ha.continuous,ha.map_nhds_eq x ▸ image_mem_map hk⟩
  obtain ⟨D⟩ := H q hq
  exact ⟨D.K,D.compact,D.safe _ D.here D.before (D.zero.trans_lt D.width_pos)⟩

variable [T2Space X] [T2Space B] (hM : M.SymbolsC3) (R : M.DiamondOrder)

theorem bounded (ha : Continuous a) : (hM.causal R).BoundedCollar a m := by
  intro p hp
  obtain ⟨D⟩ := H p hp
  exact ⟨D.patch D.width,(D.opened le_rfl).mem_nhds (D.at_point D.width_pos),D.K,
    D.compact,fun x hx y hy => (D.link ha le_rfl (x := y) (y := x) hy hx).1⟩

theorem refine {U : Set X} (ha : Continuous a) (hd : ∀ q, q ∈ range a ∨ q ∈ m)
    (hu : Collared a m U) :
    ∃ V : Set X, V ⊆ U ∧ Collared a m V ∧ IsOpen V ∧ (hM.causal R).Past V := by
  have hex (p : m) : ∃ W ∈ 𝓝 (p : B), IsOpen W ∧ a ⁻¹' W ⊆ U ∧
      (hM.causal R).Past (a ⁻¹' W) := by
    obtain ⟨D⟩ := H p p.property
    obtain ⟨δ,hδ,h₁,h₂⟩ := D.shrink (V := U)
      fun q _ hq => hu q ((hd q).resolve_left hq)
    exact ⟨D.patch δ,(D.opened h₁).mem_nhds (D.at_point hδ),D.opened h₁,h₂,
      fun x y hy h => D.link ha h₁ (x := x) (y := y) h hy⟩
  choose W hW ho hs hp using hex
  refine ⟨⋃ p : m, a ⁻¹' W p,iUnion_subset hs,?_,isOpen_iUnion fun p => (ho p).preimage ha,?_⟩
  · exact fun q hq => ⟨_,hW ⟨q,hq⟩,subset_iUnion (fun p => a ⁻¹' W p) ⟨q,hq⟩⟩
  intro x y hy h
  obtain ⟨p,hp'⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨p,hp p x y hp' h⟩

end HasBoxes
end Vacuum.Global.Ambient
