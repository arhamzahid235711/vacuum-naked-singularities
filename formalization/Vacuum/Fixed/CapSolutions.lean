module

public import Vacuum.Fixed.CapCharts
public import Vacuum.Fixed.Normalized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small amplitudes with the continuity proof in physical moments

The upper estimates are fixed before selecting the expansion
radius and then the amplitude. AR1 supplies uniform bounds for
the expansion and angular displacement in exactly this order.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed
open Zonal

variable {k l n : ℕ} {z : Coeff} {u : Twist} {F : Family}
  {Y : ℝ → ℝ → Axes} {U : ℝ → ℝ → Cuts} {G : ℝ → ℝ → Expansions}
  {r L M : ℝ}

structure AdmissibleRadii (n : ℕ) (F : Inputs → Cap) (z : Coeff) (r d s : ℝ) : Prop where
  expansion : ∀ x ∈ domain z r d, ‖(F x).expansion‖ ≤ d
  inverse : ∀ x ∈ domain z r d, invBound n * ((F x).metricError + (F x).angleError) ≤ 1/2
  ball : ∀ x ∈ domain z r d,
    6 * invBound n * ((F x).metricError + (F x).angleError) * s ≤ r

private theorem positive : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := eventually_mem_nhdsWithin

private theorem zeroLimit : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_right nhdsWithin_le_nhds

private theorem small (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), a*y < b := by
  have ht : Tendsto (fun y : ℝ => a*y) (𝓝[>] 0) (𝓝 0) := by
    simpa using zeroLimit.const_mul a
  exact ht.eventually_lt_const hb

theorem RayLimits.radii (A : RayLimits F z r) (n : ℕ) (hr : 0 < r)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (H : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ x ∈ domain (ε • z) (r*ε) d,
        (F d ε x).metricError ≤ M * (ε^2 + d + ε^2*d)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      AdmissibleRadii n (F d ε) (ε • z) (r*ε) d (L*ε) := by
  obtain ⟨η,hη,hE⟩ := A.expansion
  filter_upwards [positive,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),H,hE,A.angles,
    hη.eventually_lt_const zero_lt_one,
    small (invBound n * (3*M+1)) (by norm_num : (0:ℝ) < 1/2),
    small (6 * invBound n * (3*M+1) * L) hr] with d hd hd' hT hc ha hηd hs ht
  have hε : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using zeroLimit.pow 2
  filter_upwards [positive,hε.eventually_lt_const hd,hT,
    hc d (by nlinarith),ha d hd] with ε he he' hm hb hθ
  have hh (x) (hx : x ∈ domain (ε • z) (r*ε) d) :
      (F d ε x).metricError + (F d ε x).angleError ≤ (3*M+1)*d := by
    apply (add_le_add (hm x hx) (hθ x hx)).trans
    have h : ε^2 + d + ε^2*d ≤ 3*d := by nlinarith [sq_nonneg ε]
    linarith [mul_le_mul_of_nonneg_left h hM]
  have hp := invBound_pos n
  refine ⟨hb,?_,?_⟩
  · intro x hx
    apply (mul_le_mul_of_nonneg_left (hh x hx) hp.le).trans
    rw [← mul_assoc]
    exact hs.le
  intro x hx
  calc
    _ ≤ 6 * invBound n * ((3*M+1)*d) * (L*ε) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hh x hx) (by positivity)) (by positivity)
    _ = 6 * invBound n * (3*M+1) * L * d * ε := by ring
    _ ≤ r * ε := mul_le_mul_of_nonneg_right ht.le he.le

/-- No lower-order operator bound or continuity assumption on
individual modes is required here. The continuity of the height
map and lower-order metric still come from the trial caps. -/
theorem cap_solutions (hk : 8 ≤ k) (hu : Target k z u)
    (hr : 0 < r) (hL : ‖z‖ ≤ L) (hM : 0 ≤ M)
    (H : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      TrialGeometry k (l/2) (F d ε) (U d ε) (G d ε) (Y d ε) (ε • z) (r*ε) d (L*ε) ∧
      ∀ x ∈ domain (ε • z) (r*ε) d,
        (F d ε x).metricError ≤ M * (ε^2 + d + ε^2*d))
    (A : RayLimits F z r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Physical l (F d ε) (U d ε) (G d ε) (Y d ε) (u.scale ε) (ε • z) (r*ε) d := by
  have hR := A.radii (l/2) hr ((norm_nonneg z).trans hL) hM
    (H.mono fun _ hd => hd.mono fun _ he => he.2)
  filter_upwards [positive,H,hR] with d hd ht hb
  filter_upwards [positive,ht,hb] with ε hε he b
  have hz : ‖ε • z‖ ≤ L*ε := by
    rw [norm_smul,Real.norm_of_nonneg hε.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hL hε.le
  have h := he.1.both hk (mul_pos hr hε).le hd.le hz b.expansion b.inverse b.ball
  exact h.physical (hu.scale ε) (he.1.recorded hk)

end Vacuum.Fixed
