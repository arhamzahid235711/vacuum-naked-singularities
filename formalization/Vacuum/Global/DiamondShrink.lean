module

public import Vacuum.Global.LevelCausality

/-!
# Small causal diamonds from compact diamonds and causality

All diamonds with endpoints near a fixed pair fit in a prescribed
open neighborhood of the original diamond. No strong causality axiom
or limit-curve theorem is used.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient.DiamondOrder

variable {X I : Type*} [TopologicalSpace X] {M : Ambient X I} (R : M.DiamondOrder)

def between (x y : X) := {z | R.rel x z ∧ R.rel z y}

variable {R} {x y z : X} {W : Set X}

theorem interval_left (hy : R.rel y z) : R.between x y ⊆ R.between x z :=
  fun _ h => ⟨h.1,R.trans h.2 hy⟩

theorem interval_right (hx : R.rel x y) : R.between y z ⊆ R.between x z :=
  fun _ h => ⟨R.trans hx h.1,h.2⟩

variable [T2Space X]

theorem contains_near (hw : IsOpen W) (hh : R.between x y ⊆ W) :
    ∀ᶠ u in 𝓝 (x,y), R.between u.1 u.2 ⊆ W := by
  obtain ⟨a,_,_,_,ha,_⟩ := M.box x (univ_mem (f := 𝓝 x))
  obtain ⟨_,_,b,_,_,hb⟩ := M.box y (univ_mem (f := 𝓝 y))
  let K := R.between a b \ W
  have hk : IsCompact K := (R.compact a b).diff hw
  let G := {q : (X × X) × X | R.rel q.1.1 q.2 ∧ R.rel q.2 q.1.2}
  have hg : IsClosed G := (R.closed.preimage
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
      (R.closed.preimage (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hs : {(x,y)} ×ˢ K ⊆ Gᶜ := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩ h
    change u = (x,y) at hu
    subst u
    exact hz.2 (hh h)
  obtain ⟨U,V,ho,_,hu,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton hk hg.isOpen_compl hs
  filter_upwards [ho.mem_nhds (hu (mem_singleton _)),
    (continuousAt_fst (p := (x,y))).tendsto.eventually ha.right_near,
    (continuousAt_snd (p := (x,y))).tendsto.eventually hb.left_near] with u hu' ha' hb' z hz
  by_contra hn
  have hK : z ∈ K := ⟨⟨R.trans (R.contains ha'.link) hz.1,R.trans hz.2 (R.contains hb'.link)⟩,hn⟩
  exact hsub (show (u,z) ∈ U ×ˢ V from ⟨hu',hv hK⟩) hz

theorem shrink (R : M.DiamondOrder) (hw : IsOpen W) (hx : x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ∀ u ∈ V, ∀ v ∈ V, R.between u v ⊆ W := by
  have h : R.between x x ⊆ W := fun z hz => (R.antisymm hz.1 hz.2) ▸ hx
  obtain ⟨A,hA,B,hB,hh⟩ := mem_nhds_prod_iff.mp (contains_near hw h)
  obtain ⟨V,hv,ho,hx'⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hA hB) (hw.mem_nhds hx))
  exact ⟨V,ho,hx',fun _ hy => (hv hy).2,fun u hu v hv' =>
    hh (show (u,v) ∈ A ×ˢ B from ⟨(hv hu).1.1,(hv hv').1.2⟩)⟩

end Vacuum.Global.Ambient.DiamondOrder
