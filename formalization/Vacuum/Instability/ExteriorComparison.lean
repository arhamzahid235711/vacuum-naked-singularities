module

public import Vacuum.Instability.Axis

/-!
# The mixed comparison surface

The earlier piece is the region V ≤ −U, with the puncture automatically
absent. Identification of its open part and one crossing germ do not
assert a common future collar of the entire mixed surface.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Product
variable {M N : Cone} (P : Product M)

def before := P.place '' {p | p.2.val 0 ≤ -2*p.1.val}
def spatial := P.place '' {p | p.2.val 0 = -2*p.1.val}
def portion := P.place '' {p | p.2.val 0 < -2*p.1.val}

def localIso (F : M.B → N.B) (x : M.X) : Prop :=
  ∃ y : N.X, F (M.a x) = N.a y ∧
  ∃ i j, x ∈ (M.atlas.base i).source ∧ y ∈ (N.atlas.base j).source ∧
  ∃ Φ, IsometryJet (M.atlas.data i) (N.atlas.data j) Φ (M.atlas.base i x) ∧
    ∀ᶠ p in 𝓝 x, Φ (M.atlas.base i p) ∈ (N.atlas.base j).target ∧
      F (M.a p) = N.a ((N.atlas.base j).symm (Φ (M.atlas.base i p)))

def futurePart (F : M.B → N.B) : Set N.X := {x | N.a x ∉ F '' P.before}
def mixedFace (F : M.B → N.B) :=
  (F '' P.spatial) ∪ (range N.e \ F '' P.portion)

structure SamePast (F : M.B → N.B) : Prop where
  homeo : IsEmbedding (P.before.domRestrict F)
  interior : MapsTo F (P.before ∩ range M.a) (range N.a)
  onMark : ∀ k, M.e k ∈ P.before → F (M.e k) = N.e k
  past : ∀ x, M.a x ∈ P.portion → localIso (M := M) (N := N) F x
  edge : ∀ q ∈ P.spatial ∩ range M.e, ∃ G : OpenPartialHomeomorph M.B N.B,
    q ∈ G.source ∧ EqOn G F (P.before ∩ G.source) ∧
    (∀ k, M.e k ∈ G.source → G (M.e k) = N.e k) ∧
    ∀ x, M.a x ∈ G.source → localIso (M := M) (N := N) G x
  openLater : IsOpen (P.futurePart (N := N) F)
  boundary : N.a '' frontier (P.futurePart (N := N) F) = F '' (P.spatial ∩ range M.a)
  data : M.sameData N

def laterEnds (F : M.B → N.B) :=
  ∀ γ, N.causal (Iic 0) γ → MapsTo γ (Iic 0) (P.futurePart (N := N) F) →
    (¬ ∃ x ∈ P.futurePart (N := N) F, Tendsto γ atBot (𝓝 x)) →
    ∃ q ∈ P.mixedFace (N := N) F, Tendsto (N.a ∘ γ) atBot (𝓝 q)

def laterRegular (F : M.B → N.B) :=
  (∀ x ∈ closure (P.futurePart (N := N) F), ∃ i, x ∈ (N.atlas.base i).source ∧
    ContDiffAt ℝ 8 (N.atlas.data i).g (N.atlas.base i x)) ∧
  ∀ o t, 0 < t → ∀ y, N.point t (skyChart o y) ∈ P.mixedFace (N := N) F →
    ∃ j, N.point t (skyChart o y) ∈ (N.face j).U ∧
      ContDiffAt ℝ 8 (N.face j).coord.g ((N.face j).trace o (t,y)) ∧
      ContDiffAt ℝ 7 ((N.face j).trace o) (t,y) ∧
      Function.Injective (fderiv ℝ ((N.face j).trace o) (t,y))

def comparison :=
  ∀ (L : Cone) (F : M.B → L.B), P.SamePast (N := L) F →
    P.laterRegular (N := L) F → P.laterEnds (N := L) F →
    ∃ G, L.embedding M.toAttached G ∧ (∀ x ∈ P.before, G (F x) = x) ∧
      (L.maximal → Function.Surjective G) ∧
      (∀ᶠ s in atTop, ∀ ξ, L.lengths s ξ ≤ M.lengths s ξ)

end Product
end Vacuum.Instability
