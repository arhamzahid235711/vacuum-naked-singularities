module

public import Vacuum.Global.RegularEnlargement

/-!
# Direct regular comparison from a common marked collar

The comparison is extended in only one spacetime, the competitor.
Neither global injectivity nor an open overlap with a boundary
condition is imported. Local separation geometry, ordered endpoints
and lower collar data are the explicit geometric inputs.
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
  {R : M.DiamondOrder} {U : Set X} {f₀ : X → Y}
  {a : X → B} {b : Y → C} {m : Set B} {w : OpenPartialHomeomorph B C}

theorem NC.compare (hNC : A.NC) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (hd : R.LocalDistances)
    (hR : R.Realized) (he : R.Ends a m) (hb : R.BoundedCollar a m)
    (D : Attachment a b m w) (hc : Collared a m U) (ho : IsOpen U)
    (hp : R.Past U) (hf : M.LocalMapOn A.ambient f₀ U) (hw : Attachment.Respects a b m w f₀) :
    ∃! F, Attachment.MarkedImage M A.ambient a b m w F := by
  obtain ⟨V,f,h⟩ := DiamondOrder.largest hA.one he.timelike hc ho hp hf
  have hk := hb.missing_compact hR D he h.1.opened (hc.mono h.1.contains)
  have hfull := hNC.total hM hA hm ha h hk hd
  have hmap : M.LocalMapOn A.ambient f univ := hfull ▸ h.1.localMap
  have hr : Attachment.Respects a b m w f :=
    (hc.inter hw).mono fun x hx => (congrArg b (h.1.agrees hx.1)).trans hx.2
  exact D.of_total (hb.histories hR D.left.isEmbedding he) hmap hr hA.one he.timelike

theorem Joined.compare {Y₁ Y₂ W : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace W] [T2Space Y₁] [T2Space Y₂] [T2Space W] [RegularSpace W]
    (S : A.Joined Y₁ Y₂ W) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (hd : R.LocalDistances)
    (hR : R.Realized) (he : R.Ends a m) (hb : R.BoundedCollar a m)
    (D : Attachment a b m w) (hc : Collared a m U) (ho : IsOpen U)
    (hp : R.Past U) (hf : M.LocalMapOn A.ambient f₀ U) (hw : Attachment.Respects a b m w f₀) :
    ∃! F, Attachment.MarkedImage M A.ambient a b m w F :=
  S.nc.compare hM hA hm ha hd hR he hb D hc ho hp hf hw

end Vacuum.Global.PhysicalAtlas
