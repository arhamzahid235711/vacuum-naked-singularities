module

public import Vacuum.Fixed.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Mean and low modes for GC-027c

A finite band has the maximum norm. Its extension by zero has norm
at most its length. Constants depending on the fixed cutoff are
harmless in the projected equations.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric Set
open scoped ENNReal
namespace Vacuum.Fixed

/-- First n coordinates. For an expansion the initial one is the
mean. For a round curl the initial one has degree two. -/
abbrev Band (n : ℕ) := Fin n → ℝ

def low (n : ℕ) (x : Coeff) : Band n := fun i ↦ x i

variable {n : ℕ}

theorem low_bound (n : ℕ) (x : Coeff) : ‖low n x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_coord _ i

/-- Extension of a band by zero. -/
def extend (a : Band n) : Coeff := ∑ i : Fin n, lp.single 2 i.val (a i)

theorem extend_apply (a : Band n) (i : ℕ) :
    extend a i = if h : i < n then a ⟨i, h⟩ else 0 := by
  unfold extend
  rw [FunLike.coe_sum, Finset.sum_apply]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · exact lp.single_apply_self _ _ _
    · intro j _ hj
      exact lp.single_apply_ne _ _ _ (fun he ↦ hj (Fin.ext he.symm))
    · simp
  next h =>
    exact Finset.sum_eq_zero fun j _ ↦ lp.single_apply_ne _ _ _
      (fun he ↦ h (he.symm ▸ j.isLt))

@[simp] theorem low_extend (a : Band n) : low n (extend a) = a := by
  funext i
  simp [low, extend_apply]

theorem extend_bound (a : Band n) : ‖extend a‖ ≤ n * ‖a‖ := by
  calc ‖extend a‖ ≤ ∑ _ : Fin n, ‖a‖ := by
        apply norm_sum_le_of_le
        intro i _
        rw [lp.norm_single (by norm_num)]
        exact norm_le_pi_norm a i
    _ = n * ‖a‖ := by simp

/-- High projection after removal of n modes. -/
def high (n : ℕ) (x : Coeff) : Coeff := x - extend (low n x)

theorem high_apply (n : ℕ) (x : Coeff) (i : ℕ) :
    high n x i = if i < n then 0 else x i := by
  change x i - extend (low n x) i = _
  rw [extend_apply]
  split <;> simp [low]

theorem high_bound (n : ℕ) (x : Coeff) : ‖high n x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  rw [high_apply]
  split <;> simp

theorem high_extend (a : Band n) : high n (extend a) = 0 := by
  rw [high, low_extend, sub_self]

theorem high_sub (n : ℕ) (x y : Coeff) : high n (x - y) = high n x - high n y := by
  apply lp.ext
  funext i
  rw [high_apply]
  change (if i < n then 0 else x i - y i) = high n x i - high n y i
  rw [high_apply, high_apply]
  split <;> simp

theorem coeff_summable (x : Coeff) : Summable (fun i ↦ ‖x i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

/-- Include a mean-zero sequence in the full even spectrum. -/
def addMeanZero (x : Coeff) : Coeff :=
  ⟨fun i ↦ Nat.casesOn i 0 x, by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_nat_add_iff 1).mp (coeff_summable x)⟩

@[simp] theorem addMeanZero_zero (x : Coeff) : addMeanZero x 0 = 0 := rfl

@[simp] theorem addMeanZero_succ (x : Coeff) (i : ℕ) :
    addMeanZero x (i+1) = x i := rfl

/-- Discard the mean in a full even spectrum. -/
def dropMean (x : Coeff) : Coeff :=
  ⟨fun i ↦ x (i+1), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_nat_add_iff 1).mpr (coeff_summable x)⟩

@[simp] theorem dropMean_apply (x : Coeff) (i : ℕ) : dropMean x i = x (i+1) := rfl

theorem mean_norm_sq (x : Coeff) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖dropMean x‖ ^ 2 := by
  rw [coeff_norm_sq, coeff_norm_sq]
  exact (coeff_summable x).tsum_eq_zero_add

theorem dropMean_bound (x : Coeff) : ‖dropMean x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), mean_norm_sq x]
  exact le_add_of_nonneg_left (sq_nonneg _)

@[simp] theorem norm_addMeanZero (x : Coeff) : ‖addMeanZero x‖ = ‖x‖ := by
  have h := mean_norm_sq (addMeanZero x)
  rw [addMeanZero_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le).antisymm
    (dropMean_bound (addMeanZero x))

end Vacuum.Fixed
