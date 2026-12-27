module

public import Vacuum.Global.CylinderBoundary
public import Vacuum.Global.SlabExit

/-!
# Compactified cylinder charts and the physical atlas

Use local reduced coordinates on a neighborhood of each point of the
compact future closure. Only positive physical events are required to
have corresponding physical charts. The recovered boundary theorem
supplies all closure points needed for a lifted phase-space compact.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Vacuum.Global.Cylinder.Reduced
open PhysicalAtlas

variable {X P I W : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace W]
    (R : Reduced W) (A : PhysicalAtlas X P I)

/-- The marking into the open spacetime, with the two reduced scalars
extended on a neighborhood of the retained events. Use δ=0 for the
open future alone and δ=1 when the base is joined to the earlier
development. Values of the marking outside the retained set are unused. -/
structure Marking (X W : Type*) where
  send : ℝ × W → X
  T : X → ℝ
  Ω : X → ℝ
  δ : ℝ

def retained (J : Marking X W) : Set (ℝ × W) :=
  {z | z ∈ R.positive ∧ 0 < z.1 + J.δ}

/-- A reduced chart with regular conformal coefficients. The metric
and two scalars match in a germ at each retained point. -/
structure Patch (J : Marking X W) where
  i : I
  e : OpenPartialHomeomorph (ℝ × W) R4
  D : CoordinateData
  time : R4 → ℝ
  factor : R4 → ℝ
  clock : ∀ z ∈ e.source, time (e z) = z.1
  theta : ∀ z ∈ e.source, factor (e z) = R.Θ z
  levi : ∀ x ∈ e.target, D.LeviAt x
  regular : ∀ x ∈ e.target, ContDiffAt ℝ 2 time x
  smooth : ∀ x ∈ e.target, ContDiffAt ℝ 1 factor x
  temporal : ∀ x ∈ e.target, ∀ v, D.null x v → 0 < fderiv ℝ time x v
  active : ∀ z ∈ e.source, z ∈ R.retained J →
    J.send z ∈ (A.base i).source ∧ A.base i (J.send z) = e z ∧
    (∀ᶠ x in 𝓝 (e z), D.g x = factor x ^ 2 • (A.data i).g x) ∧
    D.g (e z) (D.T (e z)) ((A.data i).T (e z)) < 0 ∧
    J.T =ᶠ[𝓝 (J.send z)] time ∘ A.base i ∧
    J.Ω =ᶠ[𝓝 (J.send z)] factor ∘ A.base i

namespace Patch
variable {A R} {J : Marking X W} {G : Set (ℝ × W)}
    {K : Set (ℝ × W)} (e : R.Patch A J)

def past : R4 → ℝ := fun x => e.time x + J.δ

def region (hc : IsCompact K) (he : K ⊆ e.e.source) : CompactRegion where
  K := e.e '' K
  compact := hc.image_of_continuousOn (e.e.continuousOn.mono he)
  D := e.D
  T := e.time
  Ω := e.factor
  m := e.past
  levi := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.levi _ (e.e.map_source (he hz))
  time := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.regular _ (e.e.map_source (he hz))
  factor := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.smooth _ (e.e.map_source (he hz))
  past := by
    rintro _ ⟨z,hz,rfl⟩
    exact ((e.regular _ (e.e.map_source (he hz))).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).add
      contDiffAt_const
  temporal := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.temporal _ (e.e.map_source (he hz))

variable [T2Space W]

def chart (H : R.LocalComparison G) (hc : IsCompact K) (he : K ⊆ e.e.source)
    (hs : K ⊆ closure R.future) : SlabChart A where
  i := e.i
  L := e.region hc he
  physical := by
    rintro _ ⟨z,hz,rfl⟩ hθ hm
    change 0 < e.factor (e.e z) at hθ
    change 0 < e.time (e.e z) + J.δ at hm
    rw [e.theta _ (he hz)] at hθ
    rw [e.clock _ (he hz)] at hm
    obtain ⟨hsrc,hp,-⟩ := e.active _ (he hz) ⟨H.recover (hs hz) hθ,hm⟩
    rw [← hp]
    exact (A.base e.i).map_source hsrc
  barrier := by
    refine ⟨0,le_rfl,?_⟩
    rintro _ ⟨z,hz,rfl⟩ _ _ v hv
    have hreg := (e.regular _ (e.e.map_source (he hz))).differentiableAt (by norm_num)
    have hd : fderiv ℝ e.past (e.e z) = fderiv ℝ e.time (e.e z) :=
      (hreg.hasFDerivAt.add_const J.δ).fderiv
    simp only [neg_zero,zero_mul]
    change (0:ℝ) ≤ fderiv ℝ e.past (e.e z) v
    rw [hd]
    exact (e.temporal _ (e.e.map_source (he hz)) v hv).le

theorem covers (H : R.LocalComparison G) (hc : IsCompact K) (he : K ⊆ e.e.source)
    (hs : K ⊆ closure R.future) {z : ℝ × W} (hz : z ∈ K) (hp : z ∈ R.retained J) :
    (e.chart H hc he hs).Covers J.T J.Ω (fun x => J.T x + J.δ) (J.send z) := by
  obtain ⟨hsrc,hx,hg,ht,htime,hfactor⟩ := e.active _ (he hz) hp
  have he' := e.e.map_source (he hz)
  refine ⟨hsrc,?_,?_,?_,htime,hfactor,?_⟩
  · change A.base e.i (J.send z) ∈ e.e '' K
    rw [hx]
    exact mem_image_of_mem _ hz
  · change 0 < e.time (A.base e.i (J.send z)) + J.δ
    rw [hx,e.clock _ (he hz)]
    exact hp.2
  · change ConformalJet (A.data e.i) e.D e.factor (A.base e.i (J.send z))
    rw [hx]
    have hy : e.e z ∈ (A.base e.i).target := by
      rw [← hx]
      exact (A.base e.i).map_source hsrc
    exact ⟨(A.regular _ _ hy).1,e.levi _ he',
      (e.theta _ (he hz)).trans_gt (positive_value hp.1),
      (e.smooth _ he').differentiableAt one_ne_zero,hg,ht⟩
  filter_upwards [htime] with y hy
  exact congrArg (· + J.δ) hy

end Patch
end Vacuum.Global.Cylinder.Reduced
