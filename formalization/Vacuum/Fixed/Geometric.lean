module

public import Vacuum.Fixed.TrialLimit
import Mathlib.Tactic.Linarith

/-!
# The fixed points with cuts specified by their angular fields

This version takes the local formula and bounded meridional geometry
at each trial input. It derives the spectral cut estimate, the
continuity of the expansion in each coordinate, and the equality of
the full returned cut and the input cut in their common chart.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Fixed
open Meridian Zonal

abbrev Cuts := Inputs → Cut
abbrev Expansions := Inputs → ℝ → ℝ

structure TrialCuts (k : ℕ) (F : Inputs → Cap) (U : Cuts) (G : Expansions)
    (z : Coeff) (r d : ℝ) : Prop where
  trial : ∀ x ∈ domain z r d, ∃ e ≤ (1/256:ℝ), (U x).Trial (G x) e
  recording : ∀ v c, inputs v c ∈ domain z r d →
    let x := inputs v c
    (U x).Recorded (G x) k c (F x).expansion (F x).displacement
  stability : ∀ x ∈ domain z r d,
    TendstoUniformlyOn G (G x) (𝓝[domain z r d] x) heights

/-- A uniform numerical budget for the proved bound 176/256. -/
def withBudget (F : Inputs → Cap) (x : Inputs) : Cap := {F x with cutError := 1}

variable {k n : ℕ} {z : Coeff} {r d ε M L : ℝ} {F : Inputs → Cap}
  {U : Cuts} {G : Expansions}

namespace TrialCuts

theorem represents (h : TrialCuts k F U G z r d) {x : Inputs} (hx : x ∈ domain z r d) :
    Represents (k+1) (F x).expansion (G x) := by
  obtain ⟨x₁,x₂⟩ := x
  obtain ⟨⟨v,hv₀,hv⟩,⟨c,hc₀,hc⟩⟩ := hx
  have he : inputs v c = (x₁,x₂) := Prod.ext hv hc
  have ht : inputs v c ∈ domain z r d := by
    rw [he]; exact ⟨⟨v,hv₀,hv⟩,⟨c,hc₀,hc⟩⟩
  rw [← he]
  exact (h.recording v c ht).new

theorem continuous (h : TrialCuts k F U G z r d) (i : ℕ) :
    ContinuousOn (fun x => (F x).expansion i) (domain z r d) := by
  intro x hx
  have hg (y) (hy : y ∈ domain z r d) : ContinuousOn (G y) heights := by
    obtain ⟨_,_,ht⟩ := h.trial y hy
    exact ht.returned
  have he := moment_limit (hg x hx) (eventually_mem_nhdsWithin.mono hg)
    (h.stability x hx) (2*i)
  rw [ContinuousWithinAt,(h.represents hx).coordinate i]
  exact (he.const_mul _).congr' (eventually_mem_nhdsWithin.mono
    fun _ hy => ((h.represents hy).coordinate i).symm)

theorem cut (h : TrialCuts k F U G z r d) {v c : Coeff} (hx : inputs v c ∈ domain z r d) :
    CutRemainder k c (F (inputs v c)).expansion (F (inputs v c)).displacement 1 := by
  obtain ⟨e,he,ht⟩ := h.trial _ hx
  exact (ht.remainder (h.recording v c hx)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem emission (h : TrialCuts k F U G z r d)
    (hb : ∀ x ∈ domain z r d, ‖(F x).expansion‖ ≤ d) :
    Emission k (withBudget F) z r d :=
  ⟨hb,h.continuous,fun _ _ hx => h.cut hx,fun _ _ => by change (1:ℝ) < 8/7; norm_num⟩

theorem identify (h : TrialCuts k F U G z r d) {v c : Coeff}
    (hx : inputs v c ∈ domain z r d) (he : (F (inputs v c)).expansion = c) :
    let x := inputs v c
    (∀ t ∈ heights, (U x).d t = 0) ∧ EqOn (G x) (U x).input heights := by
  obtain ⟨_,hs,ht⟩ := h.trial _ hx
  have hd := (ht.detect (h.recording v c hx) hs he).2
  exact ⟨hd,ht.exact hd⟩

end TrialCuts

/-- Geometry at the fixed order and amplitude, before the radii
are chosen. These are estimates in the original angular chart. -/
structure GeometricData (k n : ℕ) (F : Inputs → Cap) (U : Cuts) (G : Expansions)
    (z : Coeff) (r d L M ε : ℝ) : Prop where
  cuts : TrialCuts k F U G (ε • z) (r*ε) d
  marking : Marking n F (ε • z) (r*ε) d (L*ε)
  metric : ∀ x ∈ domain (ε • z) (r*ε) d,
    (F x).metricError ≤ M * (ε^2 + d + ε^2*d)

theorem GeometricData.toAmplitude (h : GeometricData k n F U G z r d L M ε) :
    AtAmplitude k n (withBudget F) z r d L M ε :=
  ⟨⟨h.marking.seed,h.marking.near,h.marking.target,h.marking.control⟩,
    h.cuts.continuous,fun _ _ hx => h.cuts.cut hx,
    fun _ _ => by change (1:ℝ) < 8/7; norm_num,h.metric⟩

def ExactCut (F : Inputs → Cap) (U : Cuts) (G : Expansions) (v c : Coeff) : Prop :=
  let x := inputs v c
  (F x).expansion = c ∧ (F x).displacement = 0 ∧
    (∀ t ∈ heights, (U x).d t = 0) ∧ EqOn (G x) (U x).input heights

/-- The two prescriptions with pointwise equality of the cuts. -/
def BothExact (n : ℕ) (F : Inputs → Cap) (U : Cuts) (G : Expansions)
    (z : Coeff) (r d : ℝ) : Prop :=
  (∃ v c, ‖v-z‖ ≤ r ∧ ‖c‖ ≤ d ∧ ExactCut F U G v c ∧
    (F (inputs v c)).charts.Prescribed n z v) ∧
  (∃ c, ‖c‖ ≤ d ∧ ExactCut F U G z c)

theorem TrialCuts.identify_both (h : TrialCuts k F U G z r d)
    (b : Both n (withBudget F) z r d) : BothExact n F U G z r d := by
  obtain ⟨⟨v,a,hv,ha,he,hd,hp⟩,⟨c,hc,he',hd'⟩⟩ := b
  have hr : ‖z-z‖ ≤ r := by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans hv
  exact ⟨⟨v,a,hv,ha,⟨he,hd,h.identify (inputs_mem.mpr ⟨hv,ha⟩) he⟩,hp⟩,
    ⟨c,hc,he',hd',h.identify (inputs_mem.mpr ⟨hr,hc⟩) he'⟩⟩

/-- Both fixed-point statements for every sufficiently small
amplitude, with no coefficient remainder estimate as a premise. -/
theorem geometric_fixed_points {F : Family} {U : ℝ → ℝ → Cuts} {G : ℝ → ℝ → Expansions}
    (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (H : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      GeometricData k n (F d ε) (U d ε) (G d ε) z r d L M ε)
    (A : RayLimits F z r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      BothExact n (F d ε) (U d ε) (G d ε) (ε • z) (r*ε) d := by
  let F₀ : Family := fun d ε => withBudget (F d ε)
  have hA : RayLimits F₀ z r := ⟨A.expansion,A.angles⟩
  have hB := all_small_amplitudes (k := k) (n := n) hr hL hM
    (H.mono fun _ hd => hd.mono fun _ he => he.toAmplitude) hA
  filter_upwards [H,hB] with d hd hb
  filter_upwards [hd,hb] with ε he h
  exact he.cuts.identify_both h

end Vacuum.Fixed
