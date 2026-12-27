module

public import Vacuum.Global.CausalClosed
public import Mathlib.Order.Zorn

/-!
# First events of compact sets without a time function

The causal order on a compact set has a minimal element. Every chain
has a lower bound by the directed intersection property of compact
sets and closedness of individual causal pasts.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient.DiamondOrder

variable {X I : Type*} [TopologicalSpace X] [T2Space X] {M : Ambient X I}
    (R : M.DiamondOrder)

theorem minimum {K : Set X} (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ x ∈ K, ∀ z ∈ K, R.rel z x → z = x := by
  let : Nonempty K := hne.to_subtype
  let r (x y : K) := R.rel y x
  have hc (c : Set K) (h : IsChain r c) (hn : c.Nonempty) :
      ∃ b : K, ∀ z ∈ c, r z b := by
    let : Nonempty c := hn.to_subtype
    let P (z : c) := K ∩ {p | R.rel p z.val.val}
    have hsub {i j : c} (hij : r i.val j.val) : P j ⊆ P i :=
      fun _ hp => ⟨hp.1,R.trans hp.2 hij⟩
    have hd : Directed (· ⊇ ·) P := by
      intro i j
      by_cases he : i.val = j.val
      · rw [Subtype.ext he]
        exact ⟨j,Subset.rfl,Subset.rfl⟩
      rcases h i.property j.property he with hij|hji
      · exact ⟨j,hsub hij,Subset.rfl⟩
      exact ⟨i,Subset.rfl,hsub hji⟩
    have he (z : c) : (P z).Nonempty := ⟨z.val,z.val.property,R.contains (.refl _)⟩
    have hK (z : c) : IsCompact (P z) := hk.inter_right (R.past_closed _)
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      P hd he hK (fun z => (hK z).isClosed)
    have hall := mem_iInter.mp hp
    exact ⟨⟨p,(hall (Classical.arbitrary c)).1⟩,fun z hz => (hall ⟨z,hz⟩).2⟩
  obtain ⟨x,hx⟩ := exists_maximal_of_nonempty_chains_bounded hc
    (fun h₁ h₂ => R.trans h₂ h₁)
  exact ⟨x,x.property,fun z hz h => R.antisymm h (hx ⟨z,hz⟩ h)⟩

end Vacuum.Global.Ambient.DiamondOrder
