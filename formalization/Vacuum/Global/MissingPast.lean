module

public import Vacuum.Global.AttachedPasts

/-!
# A minimal missing event and nearby compact missing pasts

Any open set containing a collar suffices. After a first missing event
is chosen, the closed causal relation supplies a uniform causal
localization for all nearby future anchors.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {X I Y B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace C]
    {a : X → B} {b : Y → C} {m : Set B} {w : OpenPartialHomeomorph B C}
    {V : Set X}

theorem Attachment.closed_off (D : Attachment a b m w)
    (hv : Ambient.Collared a m V) {S : Set X} (hc : IsClosed S) (hs : S ⊆ Vᶜ) :
    IsClosed (a '' S) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rcases D.decompose p with ⟨x,rfl⟩|hp'
  · have hx : x ∈ Sᶜ := fun h => hp (mem_image_of_mem _ h)
    apply mem_of_superset (D.left.isOpenMap.image_mem_nhds (hc.isOpen_compl.mem_nhds hx))
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
    exact hy (D.left.injective he ▸ hz)
  obtain ⟨U,hU,hu⟩ := hv _ hp'
  apply mem_of_superset hU
  rintro _ h ⟨z,hz,rfl⟩
  exact hs hz (hu h)

namespace Ambient.DiamondOrder
variable {M : Ambient X I} (R : M.DiamondOrder)

def missing (V : Set X) (q : X) := {x | R.rel x q ∧ x ∉ V}

def First (V : Set X) (p : X) : Prop :=
  p ∉ V ∧ ∀ x ∈ R.missing V p, x = p

variable {R} [T2Space X]

theorem BoundedCollar.missing_compact [SecondCountableTopology X]
    [T2Space B] [WeaklyLocallyCompactSpace B] [SigmaCompactSpace B]
    (hc : R.BoundedCollar a m) (H : R.Realized)
    (D : Attachment a b m w) (hp : R.Ends a m)
    (ho : IsOpen V) (hv : Collared a m V) (q : X) :
    IsCompact (R.missing V q) := by
  obtain ⟨K,hK,hs⟩ := hc.containment H D.left.continuous hp q
  have hclosed : IsClosed (R.missing V q) :=
    (R.past_closed q).inter ho.isClosed_compl
  rw [D.left.isEmbedding.isCompact_iff]
  apply hK.of_isClosed_subset (D.closed_off hv hclosed (fun _ h => h.2))
  exact image_subset_iff.mpr fun x hx => hs x hx.1

theorem first (hk : ∀ q, IsCompact (R.missing V q)) (hne : V ≠ univ) :
    ∃ p, R.First V p := by
  obtain ⟨x,hx⟩ := Set.nonempty_compl.mpr hne
  obtain ⟨p,hp,hmin⟩ := R.minimum (hk x) ⟨x,R.contains (.refl x),hx⟩
  exact ⟨p,hp.2,fun z hz => hmin z ⟨R.trans hz.1 hp.1,hz.2⟩ hz.1⟩

theorem localize {p : X} (hk : ∀ q, IsCompact (R.missing V q))
    {W : Set X} (hw : IsOpen W) (hp : R.missing V p ⊆ W) :
    ∀ᶠ q in 𝓝 p, R.missing V q ⊆ W := by
  obtain ⟨_,_,z,_,_,hz⟩ := M.box p (univ_mem (f := 𝓝 p))
  let K := R.missing V z \ W
  have hc : IsCompact K := (hk z).diff hw
  have hs : K ×ˢ {p} ⊆ {r : X × X | R.rel r.1 r.2}ᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ hr
    change y = p at hy
    subst y
    exact hx.2 (hp ⟨hr,hx.1.2⟩)
  obtain ⟨U,O,_,hO,hu,ho,hsub⟩ := generalized_tube_lemma hc isCompact_singleton
    R.closed.isOpen_compl hs
  filter_upwards [hO.mem_nhds (ho (mem_singleton _)),hz.left_near] with q hq hqz
  intro x hx
  by_contra hno
  have hK : x ∈ K := ⟨⟨R.trans hx.1 (R.contains hqz.link),hx.2⟩,hno⟩
  exact hsub (show (x,q) ∈ U ×ˢ O from ⟨hu hK,hq⟩) hx.1

theorem First.localize {p : X} (h : R.First V p)
    (hk : ∀ q, IsCompact (R.missing V q)) {W : Set X} (hw : IsOpen W) (hp : p ∈ W) :
    ∀ᶠ q in 𝓝 p, R.missing V q ⊆ W :=
  DiamondOrder.localize hk hw (fun x hx => (h.2 x hx).symm ▸ hp)

theorem First.future_anchor {p : X} (h : R.First V p)
    (hk : ∀ q, IsCompact (R.missing V q)) {W : Set X} (hw : IsOpen W) (hp : p ∈ W) :
    ∃ q ∈ W, M.Before p q ∧ R.missing V q ⊆ W := by
  obtain ⟨q,hq,hW,hsub⟩ :=
    ((M.before_frequently p).and_eventually ((hw.eventually_mem hp).and (h.localize hk hw hp))).exists
  exact ⟨q,hW,hq,hsub⟩

end Ambient.DiamondOrder
end Vacuum.Global
