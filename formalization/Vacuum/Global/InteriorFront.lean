module

public import Vacuum.Global.HomogeneousFront
public import Vacuum.Global.InteriorChart

/-!
# Nonflatness from a sequence of regular interior null slices

In the supplied case the marked null hypersurfaces can be taken
strictly on the regular side. The approximants used here are local
charts on the actual solution. Tangential convergence suffices,
without a common transverse curvature modulus.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Vacuum.Global.Ambient

variable {X I ι W : Type*} [TopologicalSpace X] {A : Ambient X I} {V : Set X}
    {l : Filter ι} [NeBot l] {K : Set W} {q D : W → ℝ} {P : ℝ}

/-- Choose a regular slice close enough to a positive maximum. -/
theorem nonflat_of_interior_jets [TopologicalSpace W] (hc : IsCompact K)
    (hq : ContinuousOn q K) (hp : ∃ x ∈ K, 0 < q x)
    (hsmall : ∀ x ∈ K, D x + 4*P < 1)
    (F : W → ι → SmoothFront)
    (hjet : ∀ x ∈ K, FaceJet l (F x) K q x (D x) P)
    (hreal : ∀ x ∈ K, ∀ᶠ i in l, A.InteriorChart V (F x i).metric (F x i).point) :
    A.Nonflat V := by
  obtain ⟨x,hx,hpos⟩ := hp
  obtain ⟨ω,hω,hmax⟩ := hc.exists_isMaxOn ⟨x,hx⟩ hq
  have H := hjet ω hω
  obtain ⟨b,hb,hb'⟩ := H.trace.lower_positive hmax
    (hpos.trans_le (hmax hx)) (H.gap (hsmall ω hω))
  obtain ⟨i,hi,hchart⟩ := (hb'.and (hreal ω hω)).exists
  exact (hchart.tidal (F ω i).frame).nonflat (hb.trans hi)

theorem nonflat_of_interior_balance [TopologicalSpace W] [MeasurableSpace W]
    {area : ℝ} {μ : Measure W} (hmeas : MeasurableSet K) (hP : 0 < P) (ha : 0 < area)
    (hb : (∫ x in K, q x - D x ^ 2 / 2 ∂μ) = 8 * P * area)
    (hc : IsCompact K) (hq : ContinuousOn q K) (hsmall : ∀ x ∈ K, D x + 4*P < 1)
    (F : W → ι → SmoothFront)
    (hjet : ∀ x ∈ K, FaceJet l (F x) K q x (D x) P)
    (hreal : ∀ x ∈ K, ∀ᶠ i in l, A.InteriorChart V (F x i).metric (F x i).point) :
    A.Nonflat V :=
  nonflat_of_interior_jets hc hq (positive_of_balance hmeas hP ha hb) hsmall F hjet hreal

end Vacuum.Global.Ambient
