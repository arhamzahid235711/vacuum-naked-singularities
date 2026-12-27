module

public import Vacuum.Fixed.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order of the small parameters in GC-027e,i

The shape, spectral cutoff, integer k and relative radius r are fixed
first. The two radii of the high balls are r ε and d. Take d small
and only then ε small depending on d. No continuity in either small
parameter is assumed. The upper-limit input is stated with an
arbitrary strict upper margin to avoid real-valued suprema over
empty or unbounded sets.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric Set
namespace Vacuum.Fixed

abbrev Family := ℝ → ℝ → Inputs → Cap

/-- At fixed nonzero amplitude, the estimates other than (AR1). The
metric bound is (3) with both expansion norms bounded by d. -/
structure AtAmplitude (k n : ℕ) (F : Inputs → Cap) (z : Coeff)
    (r d L M ε : ℝ) : Prop where
  marking : Marking n F (ε • z) (r*ε) d (L*ε)
  continuous : ∀ i, ContinuousOn (fun x ↦ (F x).expansion i) (domain (ε • z) (r*ε) d)
  cut : ∀ v c, inputs v c ∈ domain (ε • z) (r*ε) d →
    let a := F (inputs v c)
    CutRemainder k c a.expansion a.displacement a.cutError
  small : ∀ x ∈ domain (ε • z) (r*ε) d, (F x).cutError < 8/7
  metric : ∀ x ∈ domain (ε • z) (r*ε) d,
    (F x).metricError ≤ M * (ε^2 + d + ε^2*d)

/-- The two conclusions of (AR1) on the same trial balls. Fixed
constants, including the projection constants, are absorbed in η
and the angular error. -/
structure RayLimits (F : Family) (z : Coeff) (r : ℝ) : Prop where
  expansion : ∃ η : ℝ → ℝ, Tendsto η (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ b > d * η d, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ x ∈ domain (ε • z) (r*ε) d, ‖(F d ε x).expansion‖ ≤ b
  angles : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ b > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ x ∈ domain (ε • z) (r*ε) d, (F d ε x).angleError ≤ b

/-- The two witnesses have no asserted equality. -/
def Both (n : ℕ) (F : Inputs → Cap) (z : Coeff) (r d : ℝ) : Prop :=
  (∃ v c, ‖v-z‖ ≤ r ∧ ‖c‖ ≤ d ∧ (F (inputs v c)).expansion = c ∧
    (F (inputs v c)).displacement = 0 ∧ (F (inputs v c)).charts.Prescribed n z v) ∧
  (∃ c, ‖c‖ ≤ d ∧ (F (inputs z c)).expansion = c ∧ (F (inputs z c)).displacement = 0)

private theorem positive_eventually : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y :=
  eventually_mem_nhdsWithin

private theorem right_zero : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_right nhdsWithin_le_nhds

private theorem small_linear (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), a*y < b := by
  have ht : Tendsto (fun y : ℝ ↦ a*y) (𝓝[>] 0) (𝓝 0) := by
    simpa using right_zero.const_mul a
  exact ht.eventually_lt_const hb

variable {k n : ℕ} {z : Coeff} {r d L M ε : ℝ}

private theorem within_radii {F : Inputs → Cap} (A : AtAmplitude k n F z r d L M ε)
    (hr : 0 ≤ r) (hd : 0 < d) (hd' : d < 1) (he : 0 < ε) (he' : ε^2 < d)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hc : ∀ x ∈ domain (ε • z) (r*ε) d, ‖(F x).expansion‖ ≤ d)
    (ha : ∀ x ∈ domain (ε • z) (r*ε) d, (F x).angleError ≤ d)
    (hs : invBound n * (3*M+1) * d < 1/2)
    (ht : 6 * invBound n * (3*M+1) * L * d < r) :
    Both n F (ε • z) (r*ε) d := by
  have H : Emission k F (ε • z) (r*ε) d := ⟨hc, A.continuous, A.cut, A.small⟩
  have hb (x) (hx : x ∈ domain (ε • z) (r*ε) d) :
      (F x).metricError + (F x).angleError ≤ (3*M+1)*d := by
    apply (add_le_add (A.metric x hx) (ha x hx)).trans
    have h : ε^2 + d + ε^2*d ≤ 3*d := by nlinarith [sq_nonneg ε]
    linarith [mul_le_mul_of_nonneg_left h hM]
  have hp := invBound_pos n
  have hrr := mul_nonneg hr he.le
  refine ⟨projected H A.marking hrr hd.le ?_ ?_, conformal H hrr hd.le⟩
  · intro x hx
    apply (mul_le_mul_of_nonneg_left (hb x hx) hp.le).trans
    rw [← mul_assoc]
    exact hs.le
  · intro x hx
    calc
      _ ≤ 6 * invBound n * ((3*M+1)*d) * (L*ε) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb x hx) (by positivity)) (by positivity)
      _ = 6 * invBound n * (3*M+1) * L * d * ε := by ring
      _ ≤ r * ε := mul_le_mul_of_nonneg_right ht.le he.le

/-- Both constructions work at every sufficiently small positive
amplitude for each sufficiently small fixed expansion radius. -/
theorem all_small_amplitudes {F : Family} (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (H : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      AtAmplitude k n (F d ε) z r d L M ε)
    (A : RayLimits F z r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Both n (F d ε) (ε • z) (r*ε) d := by
  obtain ⟨η, hη, hE⟩ := A.expansion
  filter_upwards [positive_eventually, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)), H, hE, A.angles,
    hη.eventually_lt_const zero_lt_one,
    small_linear (invBound n * (3*M+1)) (by norm_num : (0:ℝ) < 1/2),
    small_linear (6 * invBound n * (3*M+1) * L) hr] with d hd hd' hT hc ha hηd hs ht
  have hε : Tendsto (fun ε : ℝ ↦ ε^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using right_zero.pow 2
  filter_upwards [positive_eventually, hε.eventually_lt_const hd, hT,
    hc d (by nlinarith), ha d hd] with ε he he' ha' hc' hθ
  exact within_radii ha' hr.le hd hd' he he' hM hL hc' hθ hs ht

end Vacuum.Fixed
