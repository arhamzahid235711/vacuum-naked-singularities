module

public import Vacuum.Band.Cover

/-!
# Strong optical convergence on the marked cylinder

The index filter can be the positive repair parameter tending to zero.
The hypotheses do not include any of the norms in the conclusion.
The construction and the off-graph estimates on the repaired
profiles are separate geometric problems.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Band
open Geometry Optical

variable {J X ι : Type*} [TopologicalSpace J] [DiscreteTopology J] [Finite J] [Nonempty J]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure] [SFinite ν]
  {l : Filter ι} [NeBot l] {K : Set X} [CompactSpace ↥K] [Nonempty ↥K]
  {A L σ : ℝ} {d : ι → J → X → ℝ} {c : J → X → ℝ}
  {G : ι → J → ℝ × X → Profile} {g : J → ℝ × X → Profile}

structure ChartConclusions (l : Filter ι) (ν : Measure X) (K : Set X) (σ : ℝ)
    (G : ι → ℝ × X → Profile) (g : ℝ × X → Profile) : Prop where
  strong : ∀ β p : ℝ, 0 < β → β < σ → 1 ≤ p → 0 < 1-p*(1-σ) →
    StrongTwo l ν K β p G g
  covariant : ∀ (C : Connection X Profile) (p : ℝ), 1 ≤ p → 0 < 1-p*(1-σ) →
    StrongLp l (chart ν K) p (fun i => C.second (G i)) (C.second g) ∧
    MovingCut.RayLimit l (Icc 0 1) p
      (fun i (x : ↥K) t => C.second (G i) (t,x.val))
      (fun (x : ↥K) t => C.second g (t,x.val))
  shear : ∀ β : ℝ, 0 < β → β < σ →
    StrongHolder l (cylinder K) β (fun i => shearExtension (G i)) (shearExtension g)
  reference : ∀ (x : ↥K) (s : ℝ), 0 < s →
    cutShear (chartRays K g x).G s = shearExtension g (compact s,x.val)
  approx : ∀ i (x : ↥K) (s : ℝ), 0 < s →
    cutShear (chartRays K (G i) x).G s = shearExtension (G i) (compact s,x.val)

omit [CompactSpace ↥K] [Nonempty ↥K] in
theorem Profiles.chart {G : ι → ℝ × X → Profile} {g : ℝ × X → Profile}
    {c : X → ℝ} {d : ι → X → ℝ} (h : Profiles l K A L σ d c G g) :
    ChartConclusions l ν K σ G g :=
  ⟨fun _ _ => h.estimates.strong,fun C _ => C.convergence h.estimates,
    fun _ => h.shear,fun x _ => h.ref.shear_eq x,
    fun i x _ => ((h.members i).regular (d i)).shear_eq x⟩

/-- One estimate on the entire angular index space. In particular the
radius at which the error becomes small may not depend on the direction. -/
structure AffineConclusions {D : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (l : Filter ι) (Q : ι → D → Ray) (q : D → Ray)
    (ha : ∀ i, Family (Q i)) (h : Family q) : Prop where
  optical : Tendsto (fun i => Data.mark (Q i) (ha i)) l (𝓝 (Data.mark q h))
  quadratic : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ ξ,
    IntegrableOn ((Q i ξ).energy (q ξ)) (Ioi 0) ∧ shearError (Q i) q ξ ≤ ε
  powers : ∀ p : ℝ, 1 ≤ p → MovingCut.RayLimit l (Ioi 0) p
    (fun i ξ => cutShear (Q i ξ).G) (fun ξ => cutShear (q ξ).G)
  slope : ∀ ξ, Tendsto (deriv (area ∘ (q ξ).G)) atTop (𝓝 ((q ξ).F 1))
  slopes : ∀ i ξ, Tendsto (deriv (area ∘ (Q i ξ).G)) atTop (𝓝 ((Q i ξ).F 1))
  tail : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, |(Q i ξ).F 1 - (q ξ).F 1| < ε
  lower : ∃ m : ℝ, 0 < m ∧
    (∀ ξ, m ≤ (q ξ).F 1 ∧ ∀ s, 0 < s → m ≤ deriv (area ∘ (q ξ).G) s) ∧
    ∀ᶠ i in l, ∀ ξ, m ≤ (Q i ξ).F 1 ∧ ∀ s, 0 < s → m ≤ deriv (area ∘ (Q i ξ).G) s
  tidal : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, IntegrableOn ((Q i ξ).tidalError (q ξ)) (Ioi 0) ∧
    (∫ s in Ioi 0, (Q i ξ).tidalError (q ξ) s) < ε

/-- Joint and raywise convergence in one statement, using the actual
vacuum equation along the reference null congruences off a single cut. -/
theorem marked_optics (h : Cover l K A L σ d c G g)
    (hv : ∀ ξ, ∃ t : ℝ, ∀ s, 0 < s → s ≠ t → (rays K g ξ).VacuumAt s) :
    (∀ j, ChartConclusions l ν K σ (fun i => G i j) (g j)) ∧
    AffineConclusions l (fun i => rays K (G i)) (rays K g) h.families h.family := by
  have hc : Convergence l (fun i => rays K (G i)) (rays K g) :=
    ⟨Eventually.of_forall h.families,h.family,h.uniform⟩
  obtain ⟨ht,hp,hs,hs',ha,hm,_,hr⟩ :=
    marked_convergence h.families h.family hv h.uniform (Eventually.of_forall h.second) h.tube
  exact ⟨fun j => (h j).chart,ht,fun _ he => hc.quadratic he,hp,hs,hs',ha,hm,hr⟩

end Vacuum.Band
