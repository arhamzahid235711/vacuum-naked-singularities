module

public import Vacuum.Repair.Single
public import Vacuum.Repair.JetSeries

/-!
# Summing shells at a freely chosen centre scale
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair.Newton

def outerSum (p : ℝ) := (1 - (2:ℝ)^p)⁻¹
def innerSum (p : ℝ) := (2⁻¹:ℝ)^p * (1 - (2⁻¹:ℝ)^p)⁻¹

variable {p q s : ℝ}

lemma outerSum_pos (hp : p < 0) : 0 < outerSum p := by
  have hh := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hp
  exact inv_pos.mpr (sub_pos.mpr hh)

lemma innerSum_pos (hp : 0 < p) : 0 < innerSum p := by
  have hh := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hp
  exact mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hh))

lemma large_sum (hs : 0 < s) (hp : p < 0) :
    HasSum (fun n => large s n ^ p) (s^p * outerSum p) := by
  have hh := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hp
  apply ((hasSum_geometric_of_lt_one (by positivity) hh).mul_left (s^p)).congr_fun
  intro n
  unfold large
  rw [Real.mul_rpow hs.le (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num)]

lemma small_sum (hs : 0 < s) (hp : 0 < p) :
    HasSum (fun n => small s (n+1) ^ p) (s^p * innerSum p) := by
  have hh := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hp
  apply (((hasSum_geometric_of_lt_one (by positivity) hh).mul_left
    ((2⁻¹:ℝ)^p)).mul_left (s^p)).congr_fun
  intro n
  unfold small
  rw [Real.mul_rpow hs.le (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2⁻¹), mul_comm ((n+1:ℕ):ℝ),
    Real.rpow_mul_natCast (by norm_num), pow_succ']

lemma both_sum (hs : 0 < s) (hp : p < 0) (hq : 0 < q) (A B : ℝ) :
    HasSum (fun n => A * large s n ^ p + B * small s (n+1) ^ q)
      (A * (s^p * outerSum p) + B * (s^q * innerSum q)) :=
  ((large_sum hs hp).mul_left A).add ((small_sum hs hq).mul_left B)

lemma both_bound {F : ℕ → ℝ} {z : ℝ} (hz : HasSum F z)
    (hs : 0 < s) (hp : p < 0) (hq : 0 < q) (A B : ℝ)
    (h : ∀ n, |F n| ≤ A * large s n ^ p + B * small s (n+1) ^ q) :
    |z| ≤ A * (s^p * outerSum p) + B * (s^q * innerSum q) :=
  hz.norm_le_of_bounded (both_sum hs hp hq A B) h

end Vacuum.Repair.Newton
