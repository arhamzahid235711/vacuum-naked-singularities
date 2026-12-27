module

public import Vacuum.Instability.Development

/-!
# Physical inward normal lengths

The length is the supremum of times reached by physical affine
geodesics in this very interior with the prescribed boundary
velocity. An inward null vector has pairing −2 with the generator
and annihilates the tangent plane of the affine cut.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global

namespace Cone
variable (M : Cone)

def startsInward (s : ℝ) (ξ : Sky) (γ : ℝ → M.X) : Prop :=
  Tendsto (M.a ∘ γ) (𝓝[>] (0:ℝ)) (𝓝 (M.point s ξ)) ∧
  ∃ j, M.point s ξ ∈ (M.face j).U ∧
    let C := M.face j
    let x := C.launch ξ s
    ∃ v, Tendsto (deriv (C.f ∘ M.a ∘ γ)) (𝓝[>] (0:ℝ)) (𝓝 v) ∧
      C.coord.null x v ∧ C.coord.g x (C.speed s ξ) v = -2 ∧
      ∀ i, C.coord.g x (C.screen ξ s 0 i) v = 0

def reaches (s : ℝ) (ξ : Sky) (b : ℝ) :=
  0 < s ∧ 0 < b ∧ ∃ γ, M.startsInward s ξ γ ∧ M.atlas.OpenGeodesic (Ioo 0 b) γ

def lengths : EndLength Sky :=
  fun s ξ => ⨆ b : ℝ, ⨆ _ : M.reaches s ξ b, ENNReal.ofReal b

def futureComplete : Prop :=
  M.nullComplete ∧
  (∀ s : ℝ, 0 < s → ∀ ξ, ∃ γ, M.startsInward s ξ γ ∧ M.atlas.OpenGeodesic (Ioi 0) γ) ∧
  AllNormalsInfinite M.lengths ∧ CompleteEnd M.lengths

def incomplete : Prop :=
  (∀ s : ℝ, 0 < s → ∀ ξ, ∃ b, M.reaches s ξ b) ∧
    IncompleteEnd M.lengths ∧ ¬CompleteEnd M.lengths

end Cone
end Vacuum.Instability
