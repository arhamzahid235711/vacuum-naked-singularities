module

public import Vacuum.Fixed.MomentGraph
public import Vacuum.Fixed.ProjectedEstimate
public import Vacuum.Fixed.Physical
import Mathlib.Tactic.Linarith

/-!
# Rematching the input field on each trial cap

These hypotheses give the lower-order continuity directly in the
metric and in the marked heights. The two physical curls are
recorded for the full synthesized ball. The field used in the
geometric trial is only required to represent the proposed input.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Fixed
open Zonal

structure CapCharts (k n : ℕ) (S : Set Inputs) (F : Inputs → Cap) (Y : Axes) : Prop where
  upper : ∀ x ∈ S, UpperRows k n (F x).charts (Y x).g (Y x).r
    (F x).metricError (F x).angleError
  scalar : ∃ c : Inputs → Coeff, ContinuousOn c S ∧
    ∀ x ∈ S, Represents (k+1) (c x) (Y x).g.φ
  height : ContinuousOn (fun p : Inputs × ℝ => (Y p.1).r.F p.2) (S ×ˢ heights)
  curl : ∀ x ∈ S, ∀ v, Represents k ((F x).charts.markedB v)
    ((Y x).g.B (synthTwist k v) ∘ (Y x).r.F)
  equivariant : ∀ x ∈ S, (Y x).r.Equivariant
  drift : ∀ x ∈ S, (Y x).p.Regular
  field : ∀ v c, inputs v c ∈ S → Target k v (Y (inputs v c)).z

theorem domain_compact (z : Coeff) (r d : ℝ) : IsCompact (domain z r d) :=
  (compactBall_isCompact _ _ _).prod (compactBall_isCompact _ _ _)

variable {k n : ℕ} {S : Set Inputs} {F : Inputs → Cap} {Y : Axes}
    {U : Cuts} {G : Expansions} {r d s : ℝ} {z : Coeff}

namespace CapCharts
variable (h : CapCharts k n S F Y)
include h

theorem moving : Moving k S (fun x => (F x).charts) (fun x => (Y x).g) (fun x => (Y x).r) := by
  obtain ⟨c,hc,hc'⟩ := h.scalar
  exact ⟨⟨c,hc,fun x hx => ⟨(h.upper x hx).scalar,(h.upper x hx).even,hc' x hx⟩⟩,
    fun x hx => (h.upper x hx).labels,h.height,fun x hx => (h.upper x hx).changed,h.curl⟩

theorem near (hk : 8 ≤ k) (x) (hx : x ∈ S) :
    (F x).charts.Near n (F x).metricError (F x).angleError :=
  (h.upper x hx).near (by omega)

/-- The response evaluated at the trial field itself uses the
same physical angular chart and both of its actual curls. -/
theorem recorded (hk : 8 ≤ k) {v c : Coeff} (hx : inputs v c ∈ S) :
    (Y (inputs v c)).Recorded k v (F (inputs v c)).charts := by
  let x := inputs v c
  have hz := h.field v c hx
  have hm := h.upper _ hx
  obtain ⟨ha,hb⟩ := (synth_target (k := k) (by omega) v).conformal_curls hz (Y x).g
  refine ⟨hz,hm.scalar,hm.even,hm.labels,h.equivariant x hx,h.drift x hx,?_,?_⟩
  · exact (hm.changed v).congr (fun _ ht => ha (hm.labels.maps ht))
  exact (h.curl x hx v).congr (fun _ ht => hb (hm.labels.maps ht))

end CapCharts

/-- Input hypotheses at fixed radii. The expansion is still on
the returned cut, and neither fixed-point equality is assumed. -/
structure TrialGeometry (k n : ℕ) (F : Inputs → Cap) (U : Cuts) (G : Expansions)
    (Y : Axes) (z : Coeff) (r d s : ℝ) : Prop where
  cuts : TrialCuts k F U G z r d
  charts : CapCharts k n (domain z r d) F Y
  common : ∀ x ∈ domain z r d, (Y x).OnCut (U x)
  target : ∀ x ∈ domain z r d, (F x).charts.TargetBound n z (F x).angleError s

namespace TrialGeometry
variable (h : TrialGeometry k n F U G Y z r d s)
include h

theorem recorded (hk : 8 ≤ k) : RecordedAngles k F U Y z r d :=
  fun _ _ hx => ⟨h.charts.recorded hk hx,h.common _ hx⟩

theorem both (hk : 8 ≤ k) (hr : 0 ≤ r) (hd : 0 ≤ d) (hz : ‖z‖ ≤ s)
    (hb : ∀ x ∈ domain z r d, ‖(F x).expansion‖ ≤ d)
    (hs : ∀ x ∈ domain z r d, invBound n * ((F x).metricError + (F x).angleError) ≤ 1/2)
    (ht : ∀ x ∈ domain z r d,
      6 * invBound n * ((F x).metricError + (F x).angleError) * s ≤ r) :
    BothExact n F U G z r d := by
  have H := h.cuts.emission hb
  let V (x : Inputs) := (F x).charts.twist n z
  have hm : MapsTo V (domain z r d) (closedBall z r) := by
    intro x hx
    exact mem_closedBall_iff_norm.mpr
      (((h.charts.near hk x hx).twist_bound (hs x hx) hz (h.target x hx)).trans (ht x hx))
  have hc := h.charts.moving.continuous_twist hk (domain_compact _ _ _)
    (h.charts.near hk) hs hm
  obtain ⟨v,c,hv,hc',he,ha,hd'⟩ := H.close hr hd hc hm
  have hx := inputs_mem.mpr ⟨hv,hc'⟩
  have hp := (h.charts.near hk _ hx).solves_projections (hs _ hx) z
  change (F (inputs v c)).charts.Prescribed n z (V (inputs v c)) at hp
  rw [show V (inputs v c) = v from he] at hp
  exact h.cuts.identify_both ⟨⟨v,c,hv,hc',ha,hd',hp⟩,conformal H hr hd⟩

end TrialGeometry
end Vacuum.Fixed
