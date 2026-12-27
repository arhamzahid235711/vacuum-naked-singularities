module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.Constructions.SumProd

/-!
# An auxiliary two-sheet space for regular comparison

Only topology is attached to the two-sheet space. The comparison
will use charts of the competitor directly, so no Cauchy surface,
causal relation or attachment on this auxiliary space is required.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y)

/-- A concrete set of representatives of the gluing. -/
inductive OverlapSpace where
| ofX (x : X)
| extra (y : Y) (_ : y ∉ φ.target)

namespace OverlapSpace

def inclX (x : X) : OverlapSpace φ := ofX x

def ofY (y : Y) : OverlapSpace φ := by
  classical
  exact if hy : y ∈ φ.target then inclX φ (φ.symm y) else extra y hy

instance : TopologicalSpace (OverlapSpace φ) :=
  TopologicalSpace.coinduced (Sum.elim (inclX φ) (ofY φ) : X ⊕ Y → OverlapSpace φ) inferInstance

theorem open_iff {S : Set (OverlapSpace φ)} :
    IsOpen S ↔ IsOpen (inclX φ ⁻¹' S) ∧ IsOpen (ofY φ ⁻¹' S) := by
  change IsOpen[TopologicalSpace.coinduced
    (Sum.elim (inclX φ) (ofY φ) : X ⊕ Y → OverlapSpace φ) inferInstance] S ↔ _
  rw [isOpen_coinduced,isOpen_sum_iff]
  rfl

theorem continuous_X : Continuous (inclX φ) :=
  continuous_def.mpr fun _ hs => ((open_iff φ).mp hs).1

theorem continuous_Y : Continuous (ofY φ) :=
  continuous_def.mpr fun _ hs => ((open_iff φ).mp hs).2

theorem inj_X : Function.Injective (inclX φ) := by
  intro x x' he
  exact ofX.inj he

theorem inj_Y : Function.Injective (ofY φ) := by
  classical
  intro y y' he
  unfold ofY at he
  split at he <;> split at he
  · exact φ.symm.injOn (by assumption) (by assumption) (ofX.inj he)
  · contradiction
  · contradiction
  exact extra.inj he

theorem xy {x : X} {y : Y} :
    inclX φ x = ofY φ y ↔ x ∈ φ.source ∧ φ x = y := by
  classical
  unfold ofY
  split
  case isTrue hy =>
    constructor
    · intro he
      rw [ofX.inj he]
      exact ⟨φ.map_target hy,φ.right_inv hy⟩
    rintro ⟨hx,rfl⟩
    rw [φ.left_inv hx]
  case isFalse hy =>
    constructor
    · intro he
      contradiction
    rintro ⟨hx,rfl⟩
    exact (hy (φ.map_source hx)).elim

theorem yx {x : X} {y : Y} :
    ofY φ y = inclX φ x ↔ y ∈ φ.target ∧ φ.symm y = x := by
  rw [eq_comm,xy]
  constructor
  · rintro ⟨hx,rfl⟩
    exact ⟨φ.map_source hx,φ.left_inv hx⟩
  rintro ⟨hy,rfl⟩
  exact ⟨φ.map_target hy,φ.right_inv hy⟩

theorem open_X : IsOpenMap (inclX φ) := by
  intro U hu
  rw [open_iff,preimage_image_eq _ (inj_X φ)]
  have he : ofY φ ⁻¹' (inclX φ '' U) = φ.target ∩ φ.symm ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      obtain ⟨hy,rfl⟩ := (yx φ).mp hxy.symm
      exact ⟨hy,hx⟩
    rintro ⟨hy,hx⟩
    exact ⟨_,hx,((yx φ).mpr ⟨hy,rfl⟩).symm⟩
  rw [he]
  exact ⟨hu,φ.symm.isOpen_inter_preimage hu⟩

theorem open_Y : IsOpenMap (ofY φ) := by
  intro V hv
  rw [open_iff,preimage_image_eq _ (inj_Y φ)]
  have he : inclX φ ⁻¹' (ofY φ '' V) = φ.source ∩ φ ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y,hy,hyx⟩
      obtain ⟨hx,rfl⟩ := (xy φ).mp hyx.symm
      exact ⟨hx,hy⟩
    rintro ⟨hx,hy⟩
    exact ⟨_,hy,((xy φ).mpr ⟨hx,rfl⟩).symm⟩
  rw [he]
  exact ⟨φ.isOpen_inter_preimage hv,hv⟩

theorem embed_X : IsOpenEmbedding (inclX φ) :=
  .of_continuous_injective_isOpenMap (continuous_X φ) (inj_X φ) (open_X φ)

theorem embed_Y : IsOpenEmbedding (ofY φ) :=
  .of_continuous_injective_isOpenMap (continuous_Y φ) (inj_Y φ) (open_Y φ)

theorem cases_xy (p : OverlapSpace φ) : (∃ x, p = inclX φ x) ∨ (∃ y, p = ofY φ y) := by
  classical
  cases p with
  | ofX x => exact Or.inl ⟨x,rfl⟩
  | extra y hy => exact Or.inr ⟨y,by simp [ofY,hy]⟩

end OverlapSpace
end Vacuum.Global
