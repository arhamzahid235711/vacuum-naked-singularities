module

public import Vacuum.Repair.SpareDerivative

/-!
# A family of smooth radial cutoffs with scale-independent derivative bounds
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

def unitGate : Scalar := fun x => Real.smoothTransition ((25 - 16 * ‖x‖^2) / 9)

def gate (s : ℝ) : Scalar := dilate s⁻¹ 1 unitGate
def gateCost (m : ℕ) : ℝ := jetPeak unitGate m * (3:ℝ)^(m:ℝ)
def cutCost (m : ℕ) : ℝ := spareCost m 0 * gateCost (m+1)

variable {m : ℕ} {a s α : ℝ} {x : Space}

lemma gateCost_pos (m : ℕ) : 0 < gateCost m :=
  mul_pos (jetPeak_pos _ _) (by positivity)

lemma cutCost_pos (m : ℕ) : 0 < cutCost m :=
  mul_pos (zero_lt_one.trans_le (spareCost_one m le_rfl)) (gateCost_pos _)

theorem unitGate_smooth : ContDiff ℝ ∞ unitGate := by
  have h : ContDiff ℝ ∞ (fun x : Space => (25 - 16 * ‖x‖^2) / 9) :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const _
  exact Real.smoothTransition.contDiff.comp h

lemma unitGate_inside (hx : ‖x‖ ≤ 1) : unitGate x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg x]

lemma unitGate_outside (hx : 5/4 ≤ ‖x‖) : unitGate x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

lemma unitGate_compact : HasCompactSupport unitGate :=
  Newton.compact_of_exterior (R := 5/4) (fun _ hx => unitGate_outside hx.le)

theorem gate_smooth (s : ℝ) : ContDiff ℝ ∞ (gate s) := dilate_smooth unitGate_smooth _ _

lemma gate_inside (hs : 0 < s) (hx : ‖x‖ ≤ s) : gate s x = 1 := by
  have he : ‖s⁻¹ • x‖ ≤ 1 := by
    rw [inverse_norm hs]
    exact (div_le_one hs).mpr hx
  simp only [gate,dilate,unitGate_inside he,mul_one]

lemma gate_outside (hs : 0 < s) (hx : 5/4*s ≤ ‖x‖) : gate s x = 0 := by
  have he : 5/4 ≤ ‖s⁻¹ • x‖ := by
    rw [inverse_norm hs]
    exact (le_div_iff₀ hs).mpr hx
  simp only [gate,dilate,unitGate_outside he,mul_zero]

lemma gate_compact (hs : 0 < s) : HasCompactSupport (gate s) :=
  Newton.compact_of_exterior (R := 5/4*s) (fun _ hx => gate_outside hs hx.le)

lemma gate_pointwise (m : ℕ) (ha : 0 < a) (hs : a ≤ s) (x : Space) :
    Pointwise m 0 (radius a x) (gateCost m) x (gate s) := by
  have hs' := ha.trans_le hs
  have hr := radius_pos ha x
  by_cases hx : 5/4*s < ‖x‖
  · apply ((Pointwise.zero m 0 _ x).mono hr (gateCost_pos m).le).congr
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact gate_outside hs' (le_of_lt hy)
  have h : Pointwise m 0 1 (jetPeak unitGate m) (s⁻¹ • x)
      (dilate s (s^(0:ℝ)) (gate s)) := by
    have he : dilate s (s^(0:ℝ)) (gate s) = unitGate := by
      rw [gate,dilate_dilate,inv_mul_cancel₀ hs'.ne',Real.rpow_zero,mul_one]
      funext y
      simp [dilate]
    rw [he]
    have hf := contDiff_infty.mp unitGate_smooth m
    exact Pointwise.of_scaled (jetPeak_pos _ _).le hf.contDiffAt
      (fun w hw => jetPeak_bound hf unitGate_compact w hw _)
  have hh := (h.undilate hs').changeScale hs' hr (by norm_num : (1:ℝ) ≤ 3)
    (by unfold radius; linarith) le_rfl
  rwa [zero_add] at hh

theorem gate_weighted (m : ℕ) (ha : 0 < a) (hs : a ≤ s) (hα : 0 < α) (hα' : α < 1) :
    Weighted m α 0 a (cutCost m) (gate s) :=
  pointwise_weighted ha le_rfl hα hα' (gate_pointwise _ ha hs)

end Vacuum.Repair
