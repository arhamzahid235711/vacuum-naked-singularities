module

public import Vacuum.Rough.AffineSecond
public import Vacuum.Rough.MarkedBand
public import Vacuum.Analysis.SignedCoefficient

/-!
# Separation at the full cut

Combine excitation from the limiting constraints, the stationary
shear calculation and the physical comparison in a one-sided band.
The index filter is arbitrary. The L² assertion is a joint one in the
marked physical measure and does not assert divergence on every ray.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Vacuum.Rough
open Geometry Optical

theorem curvature_germ {G H : ℝ → Screen} {s : ℝ} (he : G =ᶠ[𝓝 s] H) :
    markedCurvature G s = markedCurvature H s := by
  have hs : cutShear G =ᶠ[𝓝 s] cutShear H := by
    filter_upwards [he.eventuallyEq_nhds] with t ht
    have hd : sdiff (conformal ∘ G) t = sdiff (conformal ∘ H) t := by
      ext i j
      exact ((ht.fun_comp conformal).fun_comp (fun M : Screen => M i j)).deriv_eq
    rw [cutShear,cutShear,hd,ht.self_of_nhds]
  have hd : sdiff (cutShear G) s = sdiff (cutShear H) s := by
    ext i j
    exact (hs.fun_comp fun M : Screen => M i j).deriv_eq
  rw [markedCurvature,markedCurvature,hd,(he.fun_comp area).deriv_eq,hs.self_of_nhds,
    he.self_of_nhds]

variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [T2Space D]
    [CompactSpace D] [OpensMeasurableSpace D] [SecondCountableTopology D]
    {μ : Measure D} [IsFiniteMeasure μ] {K : Set (ℝ × D)} {q r : D → Ray}

/-- A regularized cone cannot have identical cut metrics throughout
any neighborhood on which the reference tidal square is infinite. -/
theorem differ (hk : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1)
    (hr : Family r) (hs : ContinuousOn (seconds r) (cyl D))
    (hn : ¬ IntegrableOn (fun p => ‖curvature q p‖^2) (interior K) (volume.prod μ)) :
    ∃ p ∈ interior K, (q p.2).G p.1 ≠ (r p.2).G p.1 := by
  by_contra! h
  apply hn
  refine ((hr.finite_square hs hk hp).mono_set interior_subset).congr ?_
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hpk
  have hg : (q p.2).G =ᶠ[𝓝 p.1] (r p.2).G := by
    have hc : Continuous (fun s : ℝ => (s,p.2)) := by fun_prop
    filter_upwards [hc.continuousAt (isOpen_interior.mem_nhds hpk)] with t ht
    exact h (t,p.2) ht
  simp only [curvature,curvature_germ hg]

open Polar
variable {ι W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {a : Area} {B : Drift a} {κ : ℝ} {m : Marking a μ}
    {T : Terminal B κ W} {F : Fields a} {d : Scalar}
    {c : D → ℝ} {l : Filter ι} [NeBot l] {Q : ι → D → Ray}
    {ε A v δ : ℝ}

/-- The square-integrability threshold and separation on every compact
neighborhood of the cut. Analytic inputs include the clock and exterior
comparison with the physical curvature, and the estimates producing
the compactified profiles and their moving envelopes. -/
theorem marked_separation_of_shear
    (g : Damping.Boundary ε A v δ κ)
    (ex : Excitation B κ F d T.F) (J : Exterior T m (curvature q))
    (hc : Measurable c) (hm : ∀ p ∈ box, J.Λ p 0 = c (m.dir p))
    (hv : ∀ ξ s, 0 < s → s ≠ c ξ → (q ξ).ShearAt s)
    (h : Convergence l Q q) (t : Tube l Q q (ε^2/64))
    (hs : ∀ᶠ i in l, ContinuousOn (seconds (Q i)) (Optical.cyl D))
    (hk : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1)
    (hcut : ∀ ξ, (c ξ,ξ) ∈ interior K) :
    ¬ IntegrableOn (fun p => ‖curvature q p‖^2) K (volume.prod μ) ∧
    ¬ IntegrableOn (fun p => ‖secondAffine q p‖^2) K (volume.prod μ) ∧
    (∀ r : D → Ray, Family r → ContinuousOn (seconds r) (Optical.cyl D) →
      ∃ p ∈ interior K, (q p.2).G p.1 ≠ (r p.2).G p.1) ∧
    (∀ᶠ i in l, IntegrableOn (fun p => ‖curvature (Q i) p‖^2) K (volume.prod μ)) ∧
    Tendsto (fun i => ∫ p in K, ‖curvature (Q i) p‖^2 ∂volume.prod μ) l atTop := by
  have he : 6*κ ≤ 1 := by linarith only [g.sign.2.1,g.size]
  have hc' : ∀ p ∈ box, (J.Λ p 0,m.dir p) ∈ interior K := by
    intro p hbox
    rw [hm p hbox]
    exact hcut _
  have hn := J.singular ex isOpen_interior hc' g.sign.1 he
  have hb := J.non_square_on ex hc' g.sign.1 he
  exact ⟨hb,h.limit.second_not_square_of_shear hc hv hk hp hb,fun _ hr hs' => differ hk hp hr hs' hn,
    (h.approx.and hs).mono fun _ hi => hi.1.finite_square hi.2 hk hp,h.blowup t hs hk hp hb⟩

theorem marked_separation
    (g : Damping.Boundary ε A v δ κ)
    (ex : Excitation B κ F d T.F) (J : Exterior T m (curvature q))
    (hc : Measurable c) (hm : ∀ p ∈ box, J.Λ p 0 = c (m.dir p))
    (hv : ∀ ξ s, 0 < s → s ≠ c ξ → (q ξ).VacuumAt s)
    (h : Convergence l Q q) (t : Tube l Q q (ε^2/64))
    (hs : ∀ᶠ i in l, ContinuousOn (seconds (Q i)) (Optical.cyl D))
    (hk : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1)
    (hcut : ∀ ξ, (c ξ,ξ) ∈ interior K) :
    ¬ IntegrableOn (fun p => ‖curvature q p‖^2) K (volume.prod μ) ∧
    ¬ IntegrableOn (fun p => ‖secondAffine q p‖^2) K (volume.prod μ) ∧
    (∀ r : D → Ray, Family r → ContinuousOn (seconds r) (Optical.cyl D) →
      ∃ p ∈ interior K, (q p.2).G p.1 ≠ (r p.2).G p.1) ∧
    (∀ᶠ i in l, IntegrableOn (fun p => ‖curvature (Q i) p‖^2) K (volume.prod μ)) ∧
    Tendsto (fun i => ∫ p in K, ‖curvature (Q i) p‖^2 ∂volume.prod μ) l atTop :=
  marked_separation_of_shear g ex J hc hm (fun ξ _ ht hn => (hv ξ _ ht hn).toShearAt)
    h t hs hk hp hcut

end Vacuum.Rough
