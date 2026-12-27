module

public import Vacuum.Repair.Problem

/-!
# Nonlinear contraction and explicit estimates on every iterate
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Repair.Problem

variable {m : ℕ} {α d a B : ℝ} {U V : Potential} {P : Problem m α d a}

theorem admissible.equation (h : P.admissible U) :
    Potential.laplace (P.advance U) = P.rhs U :=
  (Potential.inverse P.core P.weight P.weight_lt P.exponent P.exponent_lt h.rhs_bound
    (P.compact_rhs U)).1

theorem admissible.contraction (h : P.admissible U) (k : P.admissible V)
    (hΔ : Potential.Bound (m+2) α d a B (U-V)) :
    Potential.Bound (m+2) α d a (B/2) (P.advance U - P.advance V) := by
  have hh := Potential.inverse P.core P.weight P.weight_lt P.exponent P.exponent_lt
    (h.rhs_diff k hΔ) ((P.compact_rhs _).sub (P.compact_rhs _))
  rw [advance, advance, ← Potential.newton_sub h.rhs_bound (P.compact_rhs _)
    k.rhs_bound (P.compact_rhs _)]
  apply hh.2.mono P.core
  calc
    _ = feedback m α d P.M P.E * B := by unfold feedback; ring
    _ ≤ 1/2 * B := mul_le_mul_of_nonneg_right P.contract hΔ.nonneg
    _ = _ := by ring

variable (P)

theorem initial :
    Potential.Bound (m+2) α d a (P.radius/2) (P.advance 0) := by
  have hh := Potential.inverse P.core P.weight P.weight_lt P.exponent P.exponent_lt
    P.rhs_zero_bound (P.compact_rhs _)
  apply hh.2.mono P.core
  exact le_of_eq (by unfold radius R correctionSize; ring)

theorem maps {P : Problem m α d a} (h : P.admissible U) : P.admissible (P.advance U) := by
  have hu : Potential.Bound (m+2) α d a P.radius (U-0) := by rw [sub_zero]; exact h
  have hh := (h.contraction P.zero hu).add P.initial
  rw [sub_add_cancel, add_halves] at hh
  exact hh

def iterate : ℕ → Potential
  | 0 => 0
  | n+1 => P.advance (iterate n)

@[simp] lemma iterate_zero : P.iterate 0 = 0 := rfl
lemma iterate_succ (n : ℕ) : P.iterate (n+1) = P.advance (P.iterate n) := rfl

theorem bounded (n : ℕ) : P.admissible (P.iterate n) := by
  induction n with
  | zero => exact P.zero
  | succ n ih => exact maps ih

def rate (n : ℕ) := P.radius * (2⁻¹:ℝ)^n

lemma rate_nonneg (n : ℕ) : 0 ≤ P.rate n := mul_nonneg P.radius_nonneg (by positivity)

lemma rate_succ (n : ℕ) : P.rate (n+1) = P.rate n/2 := by
  unfold rate
  rw [pow_succ]
  ring

lemma rate_tendsto : Tendsto P.rate atTop (𝓝 0) := by
  unfold rate
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul P.radius

lemma increments (n : ℕ) :
    Potential.Bound (m+2) α d a (P.rate (n+1)) (P.iterate (n+1) - P.iterate n) := by
  induction n with
  | zero =>
    rw [iterate_zero, sub_zero, rate_succ, show P.rate 0 = P.radius by simp [rate]]
    exact P.initial
  | succ n ih =>
    rw [rate_succ]
    exact (P.bounded _).contraction (P.bounded _) ih

end Vacuum.Repair.Problem
