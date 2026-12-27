module

public import Vacuum.Instability.Interior
public import Vacuum.Global.ModelSky
public import Vacuum.Global.MarkedCone

/-!
# The attached spacetime and its comparison maps

The marking embeds the full model light cone, including its single
vertex. Every causal past is tested. The charts of the attached space
are one-sided. Their metric and connection extend across the boundary,
without a field equation outside.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global

structure Attached extends Interior where
  B : Type
  [boundaryTop : TopologicalSpace B]
  [boundaryT2 : T2Space B]
  [boundaryCount : SecondCountableTopology B]
  a : X → B
  e : NullCone → B
  inside : IsOpenEmbedding a
  marked : IsClosedEmbedding e
  complete : ∀ b, b ∈ range a ∨ b ∈ range e
  disjoint : Disjoint (range a) (range e)

attribute [instance] Attached.boundaryTop Attached.boundaryT2 Attached.boundaryCount

namespace Attached
variable (M : Attached)

def vertex := M.e NullCone.origin
def point (s : ℝ) (ξ : Sky) :=
  if h : 0 ≤ s then M.e (NullCone.radial h ξ) else M.vertex

/-- Parametrizing the past on the negative half-line also covers
finite open past endpoints by a smooth increasing reparametrization. -/
def past : Prop :=
  ∀ γ, M.causal (Iic 0) γ → (¬ ∃ x, Tendsto γ atBot (𝓝 x)) →
    ∃ k, Tendsto (M.a ∘ γ) atBot (𝓝 (M.e k))

structure Chart where
  U : Set M.B
  W : Set Vec
  openU : IsOpen U
  openW : IsOpen W
  f : M.B → Vec
  back : Vec → M.B
  cont : ContinuousOn f U
  contBack : ContinuousOn back (f '' U)
  left : LeftInvOn back f U
  image : f '' U ⊆ W
  h : Vec → ℝ
  wall : ContinuousOn h W
  side : f '' U = W ∩ {x | 0 ≤ h x}
  inside : f '' (U ∩ range M.a) = W ∩ {x | 0 < h x}
  coord : CoordinateData
  levi : ∀ x ∈ W, coord.LeviAt x
  inward : ∀ x ∈ W, h x = 0 → back x ≠ M.vertex →
    ContDiffAt ℝ 1 h x ∧ 0 < D (coord.T x) h x
  overlap : ∀ i x, M.a x ∈ U → x ∈ (M.atlas.base i).source →
    IsometryJet (M.atlas.data i) coord (f ∘ M.a ∘ (M.atlas.base i).symm)
      (M.atlas.base i x)

def chartsCompatible (C D : M.Chart) (n : ℕ) :=
  ∀ b ∈ C.U ∩ D.U, ∃ F : Vec → Vec, ContDiffAt ℝ n F (C.f b) ∧
    (∀ᶠ q in 𝓝 b, F (C.f q) = D.f q) ∧
    (∀ u v, C.coord.g (C.f b) u v =
      D.coord.g (D.f b) (fderiv ℝ F (C.f b) u) (fderiv ℝ F (C.f b) v)) ∧
    D.coord.g (D.f b) (D.coord.T (D.f b))
      (fderiv ℝ F (C.f b) (C.coord.T (C.f b))) < 0

variable (N : Attached)

def embedding (F : M.B → N.B) : Prop :=
  IsOpenEmbedding F ∧ (∀ k, F (M.e k) = N.e k) ∧
  ∃ φ : OpenPartialHomeomorph M.X N.X, M.atlas.IsometricImage N.atlas φ ∧
    ∀ x, F (M.a x) = N.a (φ x)

end Attached
end Vacuum.Instability
