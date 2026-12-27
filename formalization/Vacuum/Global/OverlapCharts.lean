module

public import Vacuum.Global.OverlapHausdorff
public import Vacuum.Global.GlobalExit

/-!
# Comparison in a chart of the second sheet

Local time-oriented isometric jets on the common open set suffice.
Only the second sheet supplies the target chart. We do not declare
an extension metric or a geodesic spray on the glued space.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

theorem IsometryJet.of_germ {D E : CoordinateData} {Φ Ψ : R4 → R4} {x : R4}
    (h : IsometryJet D E Φ x) (he : Ψ =ᶠ[𝓝 x] Φ) :
    IsometryJet D E Ψ x := by
  refine ⟨h.src,?_,h.reg.congr_of_eventuallyEq he,?_,?_⟩
  · rw [he.self_of_nhds]
    exact h.tgt
  · filter_upwards [he.eventually_nhds,h.metric] with y hy hh
    change Ψ =ᶠ[𝓝 y] Φ at hy
    rw [hy.self_of_nhds,hy.fderiv_eq]
    exact hh
  rw [he.self_of_nhds,he.fderiv_eq]
  exact h.future

variable {X P I Y J : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y)

/-- The local metric hypothesis on an open overlap. -/
def PhysicalAtlas.Overlap (A : PhysicalAtlas X P I) (N : Ambient Y J)
    (φ : OpenPartialHomeomorph X Y) : Prop :=
  ∀ i j x, x ∈ φ.source → x ∈ (A.base i).source → φ x ∈ (N.base j).source →
    IsometryJet (A.data i) (N.data j) (A.chartMap φ (N.base j) i) (A.base i x)

namespace OverlapSpace
variable [Nonempty X] [Nonempty Y]

def left := IsOpenEmbedding.toOpenPartialHomeomorph (inclX φ) (embed_X φ)
def right := IsOpenEmbedding.toOpenPartialHomeomorph (ofY φ) (embed_Y φ)

omit [Nonempty Y] in
theorem left_source : (left φ).source = univ :=
  IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

omit [Nonempty X] in
theorem right_source : (right φ).source = univ :=
  IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

omit [Nonempty Y] in
theorem left_target : (left φ).target = range (inclX φ) :=
  IsOpenEmbedding.toOpenPartialHomeomorph_target _ _

omit [Nonempty X] in
theorem right_target : (right φ).target = range (ofY φ) :=
  IsOpenEmbedding.toOpenPartialHomeomorph_target _ _

omit [Nonempty Y] in
theorem left_mem (x : X) : x ∈ (left φ).source := by rw [left_source]; exact mem_univ _
omit [Nonempty X] in
theorem right_mem (y : Y) : y ∈ (right φ).source := by rw [right_source]; exact mem_univ _

theorem right_in_left {y : Y} : right φ y ∈ (left φ).target ↔ y ∈ φ.target := by
  rw [left_target]
  constructor
  · rintro ⟨x,h⟩
    exact ((yx φ).mp h.symm).1
  intro h
  exact ⟨φ.symm y,((yx φ).mpr ⟨h,rfl⟩).symm⟩

theorem left_in_right {x : X} : left φ x ∈ (right φ).target ↔ x ∈ φ.source := by
  rw [right_target]
  constructor
  · rintro ⟨y,h⟩
    exact ((xy φ).mp h.symm).1
  intro h
  exact ⟨φ x,((xy φ).mpr ⟨h,rfl⟩).symm⟩

theorem change {x : X} (h : x ∈ φ.source) : (right φ).symm (left φ x) = φ x := by
  have he : left φ x = right φ (φ x) := (xy φ).mpr ⟨h,rfl⟩
  rw [he,(right φ).left_inv (right_mem φ _)]

def through (e : OpenPartialHomeomorph Y R4) : OpenPartialHomeomorph (OverlapSpace φ) R4 :=
  (right φ).symm.trans e

omit [Nonempty X] in
theorem through_apply (e : OpenPartialHomeomorph Y R4) (y : Y) :
    through φ e (right φ y) = e y := by
  change e ((right φ).symm (right φ y)) = _
  rw [(right φ).left_inv (right_mem φ y)]

omit [Nonempty X] in
theorem through_mem {e : OpenPartialHomeomorph Y R4} {y : Y} (hy : y ∈ e.source) :
    right φ y ∈ (through φ e).source :=
  ⟨(right φ).map_source (right_mem φ y),by
    change (right φ).symm (right φ y) ∈ e.source
    rwa [(right φ).left_inv (right_mem φ y)]⟩

omit [Nonempty X] in
theorem through_target (e : OpenPartialHomeomorph Y R4) : (through φ e).target ⊆ e.target :=
  fun _ h => h.1

end OverlapSpace

namespace PhysicalAtlas.Overlap
open OverlapSpace
variable [Nonempty X] [Nonempty Y] {A : PhysicalAtlas X P I} {N : Ambient Y J} {φ}

/-- Comparison hypotheses for a single competitor chart. -/
theorem comparison (h : A.Overlap N φ) (j : J) :
    A.Comparison (left φ) (through φ (N.base j)) (N.data j) := by
  refine ⟨left_source φ,?_⟩
  intro i x hi he
  have hx := (left_in_right φ).mp he.1
  have hy : (right φ).symm (left φ x) ∈ (N.base j).source := he.2
  rw [OverlapSpace.change φ hx] at hy
  apply (h i j x hx hi hy).of_germ
  have ht := (A.base i).symm.continuousAt ((A.base i).map_source hi)
  have hnear := ht.tendsto
  rw [(A.base i).left_inv hi] at hnear
  filter_upwards [hnear.eventually (φ.open_source.mem_nhds hx)] with z hz
  change N.base j ((right φ).symm (left φ ((A.base i).symm z))) =
    N.base j (φ ((A.base i).symm z))
  rw [OverlapSpace.change φ hz]

end PhysicalAtlas.Overlap
end Vacuum.Global
