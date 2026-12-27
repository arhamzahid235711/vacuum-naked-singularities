module

public import Vacuum.Global.CoordinateIsometry
public import Vacuum.Global.ODEFlow
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Physical geodesics and the all-direction completeness condition

An atlas consists of ordinary coordinate charts and corresponding
position-velocity bundle charts. The transition rule for velocity uses
the derivative of the base transition. The metric and time orientation
match on overlaps. The Christoffels are C¹ here, in the smooth physical
interior. This hypothesis is not imposed on the ambient extension.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

/-- A four-dimensional time-oriented metric in charts with its full
tangent bundle. Position and velocity coordinates are linked by the
derivative of each transition on the actual overlap. -/
structure PhysicalAtlas (X P I : Type*) [TopologicalSpace X] [TopologicalSpace P] where
  π : P → X
  base : I → OpenPartialHomeomorph X R4
  bundle : I → OpenPartialHomeomorph P (R4 × R4)
  data : I → CoordinateData
  cover : ∀ x, ∃ i, x ∈ (base i).source
  source : ∀ i p, p ∈ (bundle i).source ↔ π p ∈ (base i).source
  target : ∀ i, (bundle i).target = (base i).target ×ˢ univ
  fst : ∀ i p, p ∈ (bundle i).source → (bundle i p).1 = base i (π p)
  regular : ∀ i x, x ∈ (base i).target → (data i).LeviAt x ∧ ContDiffAt ℝ 1 (data i).Γ x
  change : ∀ i j x, x ∈ (base i).source → x ∈ (base j).source →
    IsometryJet (data i) (data j) (base j ∘ (base i).symm) (base i x)
  velocity : ∀ i j p, p ∈ (bundle i).source → p ∈ (bundle j).source →
    (bundle j p).2 = fderiv ℝ (base j ∘ (base i).symm) (base i (π p)) (bundle i p).2

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

theorem bundle_cover (p : P) : ∃ i, p ∈ (A.bundle i).source := by
  obtain ⟨i,hi⟩ := A.cover (A.π p)
  exact ⟨i, (A.source i p).mpr hi⟩

theorem continuous_projection : Continuous A.π := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i,hi⟩ := A.bundle_cover p
  have hp : (A.bundle i p).1 ∈ (A.base i).target := by
    rw [A.fst i p hi]
    exact (A.base i).map_source ((A.source i p).mp hi)
  apply (((A.base i).symm.continuousAt hp).comp (f := fun z => (A.bundle i z).1)
    ((A.bundle i).continuousAt hi).fst).congr_of_eventuallyEq
  filter_upwards [(A.bundle i).open_source.mem_nhds hi] with z hz
  rw [Function.comp_apply, A.fst i z hz, (A.base i).left_inv ((A.source i z).mp hz)]

/-- Future nonzero null, witnessed in any chart. -/
def Null (p : P) : Prop := ∃ i, p ∈ (A.bundle i).source ∧
  (A.data i).null (A.base i (A.π p)) (A.bundle i p).2

theorem null_iff {p : P} {i : I} (hi : p ∈ (A.bundle i).source) :
    A.Null p ↔ (A.data i).null (A.base i (A.π p)) (A.bundle i p).2 := by
  refine ⟨?_, fun hn => ⟨i,hi,hn⟩⟩
  rintro ⟨j,hj,hn⟩
  have hx := (A.source i p).mp hi
  apply (A.change i j _ hx ((A.source j p).mp hj)).null_pull
  rw [Function.comp_apply, (A.base i).left_inv hx, ← A.velocity i j p hi hj]
  exact hn

/-- Physical affine geodesic equations on an arbitrary parameter domain.
One-sided endpoint derivatives are part of the definition. -/
structure Geodesic (S : Set ℝ) (f : ℝ → P) : Prop where
  cont : ContinuousOn f S
  position : ∀ i t, t ∈ S → f t ∈ (A.bundle i).source →
    HasDerivWithinAt (A.base i ∘ A.π ∘ f) (A.bundle i (f t)).2 S t
  velocity : ∀ i t, t ∈ S → f t ∈ (A.bundle i).source →
    HasDerivWithinAt (fun u => (A.bundle i (f u)).2)
      ((A.data i).acceleration (A.base i (A.π (f t))) (A.bundle i (f t)).2) S t

/-- The paper's (NC), with arbitrary interior event and every future
nonzero null tangent. Time is physical affine time. -/
def NC : Prop := ∀ p, A.Null p → ∃ f, f 0 = p ∧ A.Geodesic (Ici 0) f

/-- The actual geodesic spray in a local bundle chart. -/
def spray (i : I) (z : R4 × R4) := (z.2, (A.data i).acceleration z.1 z.2)

theorem spray_lip (i : I) : LocallyLipschitzOn (A.bundle i).target (A.spray i) := by
  intro z hz
  rw [A.target] at hz
  have hΓ := ((A.regular i z.1 hz.1).2.comp z contDiffAt_fst)
  have hs : ContDiffAt ℝ 1 (A.spray i) z :=
    contDiffAt_snd.prodMk ((hΓ.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg
  obtain ⟨K,U,hU,hL⟩ := hs.exists_lipschitzOnWith
  exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩

def phase (i : I) : ODEChart P (R4 × R4) :=
  ⟨A.bundle i, A.spray i, A.spray_lip i⟩

variable {A} {S S' : Set ℝ} {f g : ℝ → P}

theorem Geodesic.restrict (h : A.Geodesic S f) (hsub : S' ⊆ S) :
    A.Geodesic S' f :=
  ⟨h.cont.mono hsub, fun i t ht hs => (h.position i t (hsub ht) hs).mono hsub,
   fun i t ht hs => (h.velocity i t (hsub ht) hs).mono hsub⟩

theorem Geodesic.phase_deriv (h : A.Geodesic S f) {t : ℝ} {i : I}
    (ht : t ∈ S) (hi : f t ∈ (A.bundle i).source) :
    HasDerivWithinAt (A.bundle i ∘ f) (A.spray i (A.bundle i (f t))) S t := by
  unfold spray
  rw [A.fst i _ hi]
  apply ((h.position i t ht hi).prodMk (h.velocity i t ht hi)).congr_of_eventuallyEq
  · filter_upwards [(h.cont t ht).preimage_mem_nhdsWithin
      ((A.bundle i).open_source.mem_nhds hi)] with u hu
    exact Prod.ext (A.fst i (f u) hu) rfl
  exact Prod.ext (A.fst i (f t) hi) rfl

theorem Geodesic.solves (h : A.Geodesic (Ici 0) f) (i : I) :
    (A.phase i).Solves f :=
  ⟨h.cont, fun _ ht hi => h.phase_deriv ht hi⟩

theorem Geodesic.unique [T2Space P] (h : A.Geodesic (Ici 0) f)
    (h' : A.Geodesic (Ici 0) g) (h₀ : f 0 = g 0) : EqOn f g (Ici 0) :=
  ODEChart.unique (A := A.phase) A.bundle_cover h'.solves h.solves h₀

/-- No continuity of a geodesic selection is assumed. -/
theorem continuous_geodesics [T2Space P] {Y : Type*} [TopologicalSpace Y]
    {V : Set Y} {G : Y → ℝ → P} (h : ∀ y ∈ V, A.Geodesic (Ici 0) (G y))
    (h₀ : ContinuousOn (fun y => G y 0) V) :
    ContinuousOn (Function.uncurry G) (V ×ˢ Ici 0) :=
  ODEChart.continuous_flow (A := A.phase) A.bundle_cover
    (fun y hy => (h y hy).solves) h₀

end PhysicalAtlas
end Vacuum.Global
