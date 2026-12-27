module

public import Vacuum.Instability.Regularity
public import Vacuum.Global.FirstImage
public import Vacuum.Global.EndLength

/-!
# The regular and collared comparison classes

The weak extension test uses an interior C² isometry and full marked
collars. The universal property on smooth solutions quantifies over
the finite spacelike Sobolev class. Its competing maps are only
required to be C¹ up to the boundary.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global

open scoped ContDiff

namespace Cone
variable (M N : Cone)

def data (o : Sky) (t : ℝ) (y : Label) : Screen :=
  if h : 0 ≤ t then
    let i := (M.cover (NullCone.radial h (skyChart o y))).choose
    (M.face i).metric o t y
  else 0

def sameData : Prop := ∀ o t, 0 < t → ∀ y, M.data o t y = N.data o t y

def smooth : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (M.atlas.data i).g (M.atlas.base i).target) ∧
    (∀ j, ContDiffOn ℝ ∞ (M.face j).coord.g (M.face j).W) ∧
    ∀ i j n, M.chartsCompatible (M.face i) (M.face j) n

def regular : Prop :=
  M.development ∧ M.toInterior.indexSix ∧
  (∀ j, ContDiffOn ℝ 6 (M.face j).coord.g (M.face j).W) ∧
  ∀ i j, M.chartsCompatible (M.face i) (M.face j) 7

def maximal : Prop := M.development ∧ ∀ (P : Cone), P.development → ∀ F : M.B → P.B,
  M.embedding P.toAttached F → Function.Surjective F

def regularMap (F : M.B → N.B) : Prop :=
  IsEmbedding F ∧ (∀ k, F (M.e k) = N.e k) ∧
  (∃ φ : OpenPartialHomeomorph M.X N.X, φ.source = univ ∧ M.atlas.FirstImage N.atlas φ ∧
    (∀ i j x, x ∈ (M.atlas.base i).source → φ x ∈ (N.atlas.base j).source →
      ContDiffAt ℝ 1 (M.atlas.chartEmbedding N.atlas φ i j) (M.atlas.base i x)) ∧
    ∀ x, F (M.a x) = N.a (φ x)) ∧
  ∀ i j k, M.e k ∈ (M.face i).U → N.e k ∈ (N.face j).U →
    ∃ Φ : Vec → Vec, ContDiffAt ℝ 1 Φ ((M.face i).f (M.e k)) ∧
      ∀ᶠ b in 𝓝 (M.e k), Φ ((M.face i).f b) = (N.face j).f (F b)

def universal : Prop :=
  M.regular ∧ ∀ P : Cone, P.regular → M.sameData P → ∃ F, P.regularMap M F

def comparable : Prop :=
  ∃ F, M.embedding N.toAttached F ∧ Function.Surjective F

end Cone
end Vacuum.Instability
