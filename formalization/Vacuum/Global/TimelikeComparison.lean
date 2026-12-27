module

public import Vacuum.Global.TimelikePasts

/-!
# Marked comparison using actual causal links and timelike endpoints

The supplied order is used only as a compact-diamond upper bound on
the causal links, without requiring path realization or any endpoint
hypothesis on arbitrary pairs of that order.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.PhysicalAtlas
open Ambient

variable {X Y I J P B C : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace B] [TopologicalSpace C]
  [T2Space X] [SecondCountableTopology X] [Nonempty X] [T2Space Y] [T2Space P]
  [T2Space B] [WeaklyLocallyCompactSpace B] [SigmaCompactSpace B] [T2Space C]
  {M : Ambient X I} {A : PhysicalAtlas Y P J}
  {U : Set X} {f₀ : X → Y}
  {a : X → B} {b : Y → C} {m : Set B} {w : OpenPartialHomeomorph B C}

theorem NC.timelike (hNC : A.NC) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (R : M.DiamondOrder)
    (he : M.PastEndpoints a m) (hb : (hM.causal R).BoundedCollar a m)
    (D : Attachment a b m w) (hc : Collared a m U) (ho : IsOpen U)
    (hp : (hM.causal R).Past U) (hf : M.LocalMapOn A.ambient f₀ U)
    (hw : Attachment.Respects a b m w f₀) :
    ∃! F, Attachment.MarkedImage M A.ambient a b m w F := by
  let P := hM.causal R
  have hk := hM.pasts R D.left.continuous he hb
  have hh := histories_of_containment (R := M.Link) M D.left.isEmbedding
    (fun _ _ => id) (fun _ _ _ => Link.trans) P.past_closed hk P.minimum
  obtain ⟨V,f,h⟩ := DiamondOrder.largest hA.one he hc ho hp.refine hf
  have hc' := hc.mono h.1.contains
  have hs (q : X) : IsCompact (P.missing V q) := by
    obtain ⟨K,hK,hs⟩ := hk q
    have hclosed : IsClosed (P.missing V q) := (P.past_closed q).inter h.1.opened.isClosed_compl
    rw [D.left.isEmbedding.isCompact_iff]
    apply hK.of_isClosed_subset (D.closed_off hc' hclosed (fun _ h => h.2))
    exact image_subset_iff.mpr fun x hx => hs x hx.1
  have hfull : V = univ := by
    by_contra hv
    have hk' := DiamondOrder.compact_refine hs h.1.opened
    obtain ⟨r,L,hr,hs⟩ := hM.pastLevels.support hk' hv
    obtain ⟨O,g,hO,h₀,hg,he'⟩ := hNC.enlarge hM hA hm ha hs h.1.opened h.1.past h.1.localMap
    exact h.no_extension hk' hr hO h₀ hg he'
  have hmap : M.LocalMapOn A.ambient f univ := hfull ▸ h.1.localMap
  have hr : Attachment.Respects a b m w f :=
    (hc.inter hw).mono fun x hx => (congrArg b (h.1.agrees hx.1)).trans hx.2
  exact D.of_total hh hmap hr hA.one he

end Vacuum.Global.PhysicalAtlas
