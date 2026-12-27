module

public import Vacuum.Repair.Prepared

/-!
# One positive admissible amplitude for every spatial radius and every outer ball
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

def repairCost (m : ℕ) (α d : ℝ) : ℝ :=
  totalSize m α d (inputCost m) (defectCost m d)

def repairThreshold (m : ℕ) (α d : ℝ) : ℝ :=
  min ((1/100) / repairCost m α d)
    ((1/2) / feedback m α d (cutCost m) (repairCost m α d))

lemma repairCost_ge (m : ℕ) (α d : ℝ) : inputCost m ≤ repairCost m α d := by
  have h := Newton.cost_pos m d α
  have h' := defectCost_pos m d
  apply le_add_of_nonneg_right
  unfold correctionSize
  positivity

lemma repairCost_pos (m : ℕ) (α d : ℝ) : 0 < repairCost m α d :=
  (inputCost_pos m).trans_le (repairCost_ge m α d)

lemma feedback_pos (m : ℕ) (α d : ℝ) :
    0 < feedback m α d (cutCost m) (repairCost m α d) := by
  have hn := Newton.cost_pos m d α
  have hp := productCost_pos m 0
  have hc := cutCost_pos m
  have hm := zero_lt_one.trans_le (nonlinearCost_ge m d)
  have hr := repairCost_pos m α d
  unfold feedback
  positivity

theorem repairThreshold_pos (m : ℕ) (α d : ℝ) : 0 < repairThreshold m α d :=
  lt_min (div_pos (by norm_num) (repairCost_pos _ _ _))
    (div_pos (by norm_num) (feedback_pos _ _ _))

variable {m : ℕ} {d α ε : ℝ}

lemma repairCost_size (hε : ε ≤ repairThreshold m α d) : repairCost m α d * ε ≤ 1/100 := by
  rw [mul_comm]
  exact (le_div_iff₀ (repairCost_pos m α d)).mp (hε.trans (min_le_left _ _))

lemma size_scaled (m : ℕ) (α d ε : ℝ) :
    totalSize m α d (inputCost m * ε) (defectCost m d * ε) = repairCost m α d * ε := by
  unfold repairCost totalSize correctionSize
  ring

lemma input_small (he : 0 ≤ ε) (hε : ε ≤ repairThreshold m α d) :
    inputCost m * ε ≤ 1 :=
  (mul_le_mul_of_nonneg_right (repairCost_ge _ _ _) he).trans
    ((repairCost_size hε).trans (by norm_num))

lemma repair_feedback (hε : ε ≤ repairThreshold m α d) :
    feedback m α d (cutCost m) (repairCost m α d * ε) ≤ 1/2 := by
  have hh := (le_div_iff₀ (feedback_pos m α d)).mp (hε.trans (min_le_right _ _))
  exact le_trans (le_of_eq (by unfold feedback; ring)) hh

lemma repair_difference (m : ℕ) (α d : ℝ) (he : 0 ≤ ε) :
    4 * correctionSize m α d (defectCost m d * ε) + ε ≤ repairCost m α d * ε := by
  rw [← size_scaled, totalSize, add_comm]
  exact add_le_add_left (le_mul_of_one_le_left he
    (le_add_of_nonneg_right (baseCost_pos m).le)) _

end Vacuum.Repair
