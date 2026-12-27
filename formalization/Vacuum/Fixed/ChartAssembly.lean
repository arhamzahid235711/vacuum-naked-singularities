module

public import Vacuum.Fixed.LowContinuity

/-!
# Assembly of the linear problem on the trial cap

The two curl operators are built afresh from the trial metric.
The input cap's A and B slots are consequently immaterial.
The transport slot acts on scalars with the one true height map.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed
open Zonal

variable {k n : ℕ} {z : Coeff} {d r s : ℝ} {F : Inputs → Cap}
    {Y : Axes} {U : Cuts} {G : Expansions}

def assembledRows (n : ℕ) (hk : 7 ≤ k) (g : Profile) (p : ℝ) :
    (Coeff →ₗ[ℝ] Coeff) × (Coeff →ₗ[ℝ] Coeff) := by
  classical
  exact if h : MetricControl k n g p then
    ((h.first hk).operator,(h.second hk).operator) else (0,0)

def assemble (n : ℕ) (hk : 7 ≤ k) (F : Inputs → Cap) (Y : Axes) (x : Inputs) : Cap :=
  let P := assembledRows n hk (Y x).g (F x).metricError
  {F x with charts := ⟨P.1,P.2,(F x).charts.back⟩}

theorem assemble_record (hk : 7 ≤ k) {x : Inputs}
    (h : MetricControl k n (Y x).g (F x).metricError)
    (he : Transport k (Y x).r (F x).charts.back) :
    Record k (assemble n hk F Y x).charts (Y x).g (Y x).r := by
  classical
  unfold assemble assembledRows
  rw [dite_eq_left h]
  exact h.recorded hk he

/-- Assumptions on the scalar fields and the given chart. The only
quantitative back-transport tests are on finite bands and one target. -/
structure AngularData (k n : ℕ) (F : Inputs → Cap) (U : Cuts) (G : Expansions)
    (Y : Axes) (z : Coeff) (r d s : ℝ) : Prop where
  cuts : TrialCuts k F U G z r d
  common : ∀ x ∈ domain z r d, (Y x).OnCut (U x)
  metric : ∀ x ∈ domain z r d, MetricControl k n (Y x).g (F x).metricError
  scalar : ContinuousOn (fun p : Inputs × ℝ => (Y p.1).g.φ p.2) (domain z r d ×ˢ heights)
  height : ContinuousOn (fun p : Inputs × ℝ => (Y p.1).r.F p.2) (domain z r d ×ˢ heights)
  transport : ∀ x ∈ domain z r d, Transport k (Y x).r (F x).charts.back
  composition : ∀ x ∈ domain z r d,
    CompositionControl k n (Y x).r (F x).charts.back (F x).angleError
  target : ∀ x ∈ domain z r d, (F x).charts.TargetBound n z (F x).angleError s
  equivariant : ∀ x ∈ domain z r d, (Y x).r.Equivariant
  drift : ∀ x ∈ domain z r d, (Y x).p.Regular
  field : ∀ v c, inputs v c ∈ domain z r d → Target k v (Y (inputs v c)).z

theorem AngularData.trial (h : AngularData k n F U G Y z r d s) (hk : 7 ≤ k) :
    TrialGeometry k n (assemble n hk F Y) U G Y z r d s := by
  have ha := fun x hx => assemble_record hk (h.metric x hx) (h.transport x hx)
  refine ⟨⟨h.cuts.trial,h.cuts.recording,h.cuts.stability⟩,?_,h.common,h.target⟩
  refine ⟨fun x hx => (ha x hx).upper hk (h.metric _ hx) (h.composition _ hx),
    ?_,h.height,fun x hx => (ha x hx).curl hk (h.metric _ hx) (h.composition _ hx).labels,
    h.equivariant,h.drift,h.field⟩
  apply scalar_continuous (m := k+1) (b := 1) (domain_compact _ _ _) h.scalar
  intro x hx
  obtain ⟨c,hc,hb,_⟩ := (h.metric x hx).metric
  exact ⟨c,hc,hb⟩

end Vacuum.Fixed
