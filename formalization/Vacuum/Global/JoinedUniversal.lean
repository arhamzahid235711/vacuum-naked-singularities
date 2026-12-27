module

public import Vacuum.Global.Attachment

/-!
# The global implication from comparison to universality over the marking

The open overlap and no-boundary-pair condition are explicit inputs
from spacelike comparison. No assertion of local Einstein uniqueness
or of existence of the open overlap is made here.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

variable {X P I Y J B C : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]

theorem Ambient.first_countable (N : Ambient Y J) : FirstCountableTopology Y := by
  constructor
  intro y
  obtain ⟨i,hi⟩ := N.cover y
  have he := (N.base i).symm.map_nhds_eq ((N.base i).map_source hi)
  rw [(N.base i).left_inv hi] at he
  rw [← he]
  infer_instance

namespace PhysicalAtlas
variable [T2Space X] [T2Space P] [T2Space Y] [SecondCountableTopology Y]
    {A : PhysicalAtlas X P I} {N : Ambient Y J} {φ : OpenPartialHomeomorph X Y}
    {a : Y → B} {b : X → C} {m : Set B} {w : OpenPartialHomeomorph B C}

theorem NC.universal (hNC : A.NC) (h : A.Overlap N φ) (hn : NoBoundaryPair φ)
    (D : Attachment a b m w) (hp : N.PastEndpoints a m)
    (hc : Ambient.Collared a m φ.target) (hr : Attachment.Respects a b m w φ.symm) :
    ∃! F, Attachment.MarkedImage N A.ambient a b m w F := by
  let : FirstCountableTopology X := A.ambient.first_countable
  have he := h.reverse (h.covers hn.closed hNC hp hc)
  exact D.universal (fun i z hz => (A.regular i z hz).2) hp he hr

/-- Conditional universal property for the joined slab construction.
The uniqueness is for maps of the spaces with their marked points
attached, agreeing with the prescribed collar identification. -/
theorem Joined.universal {Y₁ Y₂ W : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace W] [T2Space Y₁] [T2Space Y₂] [T2Space W] [RegularSpace W]
    (R : A.Joined Y₁ Y₂ W) (h : A.Overlap N φ) (hn : NoBoundaryPair φ)
    (D : Attachment a b m w) (hp : N.PastEndpoints a m)
    (hc : Ambient.Collared a m φ.target) (hr : Attachment.Respects a b m w φ.symm) :
    ∃! F, Attachment.MarkedImage N A.ambient a b m w F :=
  R.nc.universal h hn D hp hc hr

end PhysicalAtlas
end Vacuum.Global
