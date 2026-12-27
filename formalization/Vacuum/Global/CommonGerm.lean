module

public import Vacuum.Global.PastCollar

/-!
# Comparison over a marked germ without a prescribed past subcollar

Only the local isometric identification near each finite attached
point is part of the marking. The size of that neighborhood is free.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Ambient

variable {X Y I J P B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C]
  {M : Ambient X I} {N : Ambient Y J}
  {a : X → B} {b : Y → C} {m : Set B} {w : OpenPartialHomeomorph B C}

namespace Attachment

def IsometricNear (M : Ambient X I) (N : Ambient Y J)
    (a : X → B) (b : Y → C) (m : Set B) (w : OpenPartialHomeomorph B C) :=
  Collared a m {x | ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ M.LocalImage N e ∧
      ∀ᶠ z in 𝓝 x, b (e z) = w (a z)}

theorem germ [Nonempty Y] (D : Attachment a b m w) (hw : IsometricNear M N a b m w) :
    ∃ U f, Collared a m U ∧ M.LocalMapOn N f U ∧ Respects a b m w f := by
  let f (x : X) := Function.invFun b (w (a x))
  let U := {x | ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ M.LocalImage N e ∧
      ∀ᶠ z in 𝓝 x, b (e z) = w (a z)}
  have he (x : X) (hx : x ∈ U) : ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧
      M.LocalImage N e ∧ f =ᶠ[𝓝 x] e ∧ b (f x) = w (a x) := by
    obtain ⟨e,he,hm,h⟩ := hx
    have hh : f =ᶠ[𝓝 x] e := by
      filter_upwards [h] with z hz
      exact (congrArg (Function.invFun b) hz.symm).trans
        (Function.leftInverse_invFun D.right.injective (e z))
    exact ⟨e,he,hm,hh,(congrArg b hh.self_of_nhds).trans h.self_of_nhds⟩
  refine ⟨U,f,hw,?_,Collared.mono hw fun x hx => ?_⟩
  · intro x hx
    obtain ⟨e,h₁,h₂,h₃,_⟩ := he x hx
    exact ⟨e,h₁,h₂,h₃⟩
  obtain ⟨_,_,_,_,h⟩ := he x hx
  exact h

end Attachment

namespace PhysicalAtlas

variable [TopologicalSpace P] [T2Space X] [SecondCountableTopology X] [Nonempty X]
  [T2Space Y] [Nonempty Y] [T2Space P] [T2Space B] [SecondCountableTopology B] [T2Space C]
  {A : PhysicalAtlas Y P J}

theorem NC.collar (hNC : A.NC) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (R : M.DiamondOrder)
    (he : M.PastEndpoints a m) (hb : M.HasBoxes a m)
    (D : Attachment a b m w) (hw : Attachment.IsometricNear M A.ambient a b m w) :
    ∃! F, Attachment.MarkedImage M A.ambient a b m w F := by
  let : WeaklyLocallyCompactSpace B := hb.local_compact D.left D.decompose
  let : SigmaCompactSpace B := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨U,f,hU,hf,hr⟩ := D.germ hw
  obtain ⟨V,hVU,hc,ho,hp⟩ := hb.refine hM R D.left.continuous D.decompose hU
  exact hNC.timelike hM hA hm ha R he (hb.bounded hM R D.left.continuous) D hc ho hp
    (fun x hx => hf x (hVU hx)) hr

theorem Joined.collar {Y₁ Y₂ W : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace W] [T2Space Y₁] [T2Space Y₂] [T2Space W] [RegularSpace W]
    (S : A.Joined Y₁ Y₂ W) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (R : M.DiamondOrder)
    (he : M.PastEndpoints a m) (hb : M.HasBoxes a m)
    (D : Attachment a b m w) (hw : Attachment.IsometricNear M A.ambient a b m w) :
    ∃! F, Attachment.MarkedImage M A.ambient a b m w F :=
  S.nc.collar hM hA hm ha R he hb D hw

end PhysicalAtlas
end Vacuum.Global
