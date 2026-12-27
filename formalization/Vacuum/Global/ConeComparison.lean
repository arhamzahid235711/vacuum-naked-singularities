module

public import Vacuum.Global.RimTangents

/-!
# Pointwise comparison from agreement of spatial metrics
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Ambient

variable {X Y I J Z B C E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Ambient X I} {N : Ambient Y J} {a : X → B} {b : Y → C}
  {P : Cone.Marked a E} {Q : Cone.Marked b E}

namespace Cone.Marked

structure Regular (P : Marked a E) (M : Ambient X I) where
  sync : P.Synchronous M
  rim : ∀ p : P.mark, Rim M a p.val
  coord : ∀ p : P.mark, P.Coordinates (rim p)

namespace Regular

variable (U : P.Regular M) (V : Q.Regular N)

def mapped (P : Marked a E) (Q : Marked b E) (p : P.mark) : Q.mark := by
  refine ⟨P.identify Q p.val,?_⟩
  obtain ⟨x,hx⟩ := p.property
  exact ⟨x,by rw [← hx]; exact (P.identifies Q x).symm⟩

def Comparison (F : B → C) :=
  (∀ x, F (P.chart (toCone x)) = Q.chart (toCone x)) ∧
  (∀ p, Nonempty ((U.rim p).Trace (V.rim (mapped P Q p)) F)) ∧
  ∃ φ : OpenPartialHomeomorph X Y, φ.source = univ ∧ M.FirstImage N φ ∧
    ∀ x, F (a x) = b (φ x)

variable [Nonempty X] [Nontrivial E]

def data : Boundary M N a b P.mark (P.identify Q) where
  src := U.rim
  tgt p := V.rim (mapped P Q p)
  regular := by
    obtain ⟨x,hx⟩ := exists_ne (0:E)
    let p : P.mark := ⟨P.chart (toCone x),x,rfl⟩
    obtain ⟨A⟩ := (U.coord p).entry p.property
    exact ⟨p,(U.coord p).face U.sync hx rfl A,⟨A⟩⟩

theorem traces : (U.data V).C1 (P.identify Q) :=
  fun p => (U.coord p).trace (V.coord (mapped P Q p)) p.property

theorem comparison_iff (hM : M.SymbolsC3) (hN : N.SymbolsC3) (F : B → C) :
    U.Comparison V F ↔ (U.data V).Image F := by
  constructor
  · rintro ⟨he,ht,φ,hφ,hg,hf⟩
    refine ⟨ht,?_,φ,⟨hφ,?_⟩,hf⟩
    · rintro _ ⟨x,rfl⟩
      exact (he x).trans (P.identifies Q x).symm
    intro i j x hi hj
    exact hg.upgrade hM hN i j x (by rw [hφ]; exact mem_univ _) hi hj
  rintro ⟨ht,he,φ,hφ,hf⟩
  exact ⟨fun x => (he (show P.chart (toCone x) ∈ P.mark from ⟨x,rfl⟩)).trans
    (P.identifies Q x),ht,φ,hφ.full,hφ.localImage.first,hf⟩

end Regular
end Cone.Marked

namespace PhysicalAtlas

variable [TopologicalSpace Z] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  [T2Space Y] [Nonempty Y] [T2Space Z] [T2Space B] [SecondCountableTopology B] [T2Space C]
  [Nontrivial E] [ProperSpace E] {A : PhysicalAtlas Y Z J}

theorem NC.synchronous (hNC : A.NC) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (R : M.DiamondOrder)
    (U : P.Regular M) (V : Q.Regular A.ambient) (he : M.PastEndpoints a P.mark)
    (hs : U.sync.Agree V.sync) :
    ∃ F, IsOpenEmbedding F ∧ U.Comparison V F ∧ ∀ G, U.Comparison V G → G = F := by
  obtain ⟨F,hF,hc,hu⟩ := hNC.pointwise hM hA hm ha R he U.sync.boxes (P.attachment Q)
    (hs.isometry hM hA) (U.data V) (U.traces V)
  exact ⟨F,hF,(U.comparison_iff V hM hA F).mpr hc,
    fun G hG => hu G ((U.comparison_iff V hM hA G).mp hG)⟩

theorem Joined.synchronous {Y₁ Y₂ W : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace W] [T2Space Y₁] [T2Space Y₂] [T2Space W] [RegularSpace W]
    (S : A.Joined Y₁ Y₂ W) (hM : M.SymbolsC3) (hA : A.ambient.SymbolsC3)
    (hm : hM.one.vacuum) (ha : A.IsVacuum) (R : M.DiamondOrder)
    (U : P.Regular M) (V : Q.Regular A.ambient) (he : M.PastEndpoints a P.mark)
    (hs : U.sync.Agree V.sync) :
    ∃ F, IsOpenEmbedding F ∧ U.Comparison V F ∧ ∀ G, U.Comparison V G → G = F :=
  S.nc.synchronous hM hA hm ha R U V he hs

end PhysicalAtlas
end Vacuum.Global
