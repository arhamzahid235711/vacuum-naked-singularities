module

public import Vacuum.Optical.Marked

/-!
# From moving compactified fronts to marked optical convergence

The hypotheses are estimates on the compactified profiles. This theorem
uses the vacuum equations on the reference rays to propagate a positive
limiting slope backwards across the exceptional cut. Its curvature
conclusion uses a moving power envelope for the second derivative of
the conformal part and no area second derivative.

It does not construct the spacetimes or establish angular Hölder estimates.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Optical
open Geometry
variable {ι D : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    {l : Filter ι} [NeBot l] {Q : ι → D → Ray} {q : D → Ray} {σ : ℝ}

theorem marked_convergence
    (ha : ∀ i, Family (Q i)) (h : Family q)
    (hv : ∀ ξ, ∃ c : ℝ, ∀ s, 0 < s → s ≠ c → (q ξ).VacuumAt s)
    (hj : TendstoUniformlyOn (fun i => jets (Q i)) (jets q) l (cyl D))
    (hs : ∀ᶠ i in l, ContinuousOn (seconds (Q i)) (cyl D))
    (t : Tube l Q q σ) :
    Tendsto (fun i => Data.mark (Q i) (ha i)) l (𝓝 (Data.mark q h)) ∧
    (∀ p : ℝ, 1 ≤ p → MovingCut.RayLimit l (Ioi 0) p
      (fun i ξ => cutShear (Q i ξ).G) (fun ξ => cutShear (q ξ).G)) ∧
    (∀ ξ, Tendsto (deriv (area ∘ (q ξ).G)) atTop (𝓝 ((q ξ).F 1))) ∧
    (∀ i ξ, Tendsto (deriv (area ∘ (Q i ξ).G)) atTop (𝓝 ((Q i ξ).F 1))) ∧
    (∀ e > (0:ℝ), ∀ᶠ i in l, ∀ ξ, |(Q i ξ).F 1 - (q ξ).F 1| < e) ∧
    (∃ m : ℝ, 0 < m ∧
      (∀ ξ, m ≤ (q ξ).F 1 ∧ ∀ s, 0 < s → m ≤ deriv (area ∘ (q ξ).G) s) ∧
      ∀ᶠ i in l, ∀ ξ, m ≤ (Q i ξ).F 1 ∧ ∀ s, 0 < s → m ≤ deriv (area ∘ (Q i ξ).G) s) ∧
    (∀ p : ℝ, 1 ≤ p → 0 < 1-p*(1-σ) →
      MovingCut.RayLimit l (Ioo 0 1) p
        (fun i ξ => (Q i ξ).second) (fun ξ => (q ξ).second)) ∧
    (∀ e > (0:ℝ), ∀ᶠ i in l, ∀ ξ, IntegrableOn ((Q i ξ).tidalError (q ξ)) (Ioi 0) ∧
      (∫ s in Ioi 0, (Q i ξ).tidalError (q ξ) s) < e) := by
  have hc : Convergence l Q q := ⟨Eventually.of_forall ha,h,hj⟩
  refine ⟨?_,fun _ hp => hc.powers hp,hc.slopes.1,fun i ξ =>
    ((ha i).regular ξ).slopeAtTop ((ha i).cont ξ),hc.slopes.2.2,hc.lower hv,
    fun _ hp hd => t.strong hp hd,fun _ he => hc.tidal t hs he⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [Data.dist_mark]
  exact hc.distance_limit.2

end Vacuum.Optical
