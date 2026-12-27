module

public import Vacuum.Global.RimRigidity

/-!
# Universality for pointwise-marked embeddings of regular interiors

A competing map needs only the actual marking values and one-sided
C¹ traces. The common open germ occurs in the existence inputs, not
in the predicate defining competitors.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Ambient

variable {X Y I J Z B C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C]
  {M : Ambient X I} {N : Ambient Y J}
  {a : X → B} {b : Y → C} {m : Set B} {w : OpenPartialHomeomorph B C}

structure Boundary (M : Ambient X I) (N : Ambient Y J) (a : X → B) (b : Y → C)
    (m : Set B) (w : OpenPartialHomeomorph B C) where
  src : ∀ p : m, Rim M a p.val
  tgt : ∀ p : m, Rim N b (w p.val)
  regular : ∃ p : m, (src p).NullFace m ∧ Nonempty (src p).Entry

namespace Boundary
variable (D : Boundary M N a b m w)

def C1 (F : B → C) := ∀ p, Nonempty ((D.src p).Trace (D.tgt p) F)

def Image (F : B → C) := D.C1 F ∧ EqOn F w m ∧
  ∃ φ, M.IsometricImage N φ ∧ ∀ x, F (a x) = b (φ x)

variable {D} {F G : B → C}

theorem Image.unique [PreconnectedSpace X] [T2Space Y] (hF : D.Image F) (hG : D.Image G)
    (h : Attachment a b m w) (hN : N.SymbolsC1) : F = G := by
  obtain ⟨p,hp,⟨A⟩⟩ := D.regular
  obtain ⟨H⟩ := hF.1 p
  obtain ⟨K⟩ := hG.1 p
  obtain ⟨φ,hφ,hf⟩ := hF.2.2
  obtain ⟨ψ,hψ,hg⟩ := hG.2.2
  have he : EqOn F G m := fun _ hx => (hF.2.1 hx).trans (hG.2.1 hx).symm
  have hu := H.unique K h.left.continuous hN hp A he hφ hf hψ hg
  funext x
  rcases h.decompose x with ⟨y,rfl⟩|hx
  · rw [hf,hg,hu]
  exact he hx

theorem of_germ (h : Attachment.MarkedImage M N a b m w F) (hw : D.C1 w) :
    D.Image F := by
  obtain ⟨_,φ,hφ,he⟩ := h
  refine ⟨?_,fun p hp => (he.2 p hp).self_of_nhds,φ,hφ,he.1⟩
  intro p
  obtain ⟨H⟩ := hw p
  exact ⟨H.congr (he.2 p p.property)⟩

end Boundary

namespace PhysicalAtlas

variable [TopologicalSpace Z] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  [T2Space Y] [Nonempty Y] [T2Space Z] [T2Space B] [SecondCountableTopology B] [T2Space C]
  {A : PhysicalAtlas Y Z J}

theorem NC.pointwise (hNC : A.NC) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (R : M.DiamondOrder)
    (he : M.PastEndpoints a m) (hb : M.HasBoxes a m)
    (D : Attachment a b m w) (hw : Attachment.IsometricNear M A.ambient a b m w)
    (Bdy : Boundary M A.ambient a b m w) (hc : Bdy.C1 w) :
    ∃ F, IsOpenEmbedding F ∧ Bdy.Image F ∧ ∀ G, Bdy.Image G → G = F := by
  obtain ⟨F,hF,_⟩ := hNC.collar hM hA hm ha R he hb D hw
  have hf := Boundary.of_germ hF hc
  exact ⟨F,hF.1,hf,fun _ hG => hG.unique hf D hA.one⟩

theorem Joined.pointwise {Y₁ Y₂ W : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace W] [T2Space Y₁] [T2Space Y₂] [T2Space W] [RegularSpace W]
    (S : A.Joined Y₁ Y₂ W) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (R : M.DiamondOrder)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (P : Cone.Marked a E) (Q : Cone.Marked b E) (H : P.Synchronous M)
    (he : M.PastEndpoints a P.mark)
    (hw : Attachment.IsometricNear M A.ambient a b P.mark (P.identify Q))
    (Bdy : Boundary M A.ambient a b P.mark (P.identify Q)) (hc : Bdy.C1 (P.identify Q)) :
    ∃ F, IsOpenEmbedding F ∧ Bdy.Image F ∧ ∀ G, Bdy.Image G → G = F :=
  S.nc.pointwise hM hA hm ha R he H.boxes (P.attachment Q) hw Bdy hc

end PhysicalAtlas
end Vacuum.Global
