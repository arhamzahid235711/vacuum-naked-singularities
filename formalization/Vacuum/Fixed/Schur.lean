module

public import Vacuum.Fixed.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite Schur estimate for the angular products

First view the array as a matrix from pairs of input frequencies
to a single output frequency. Then apply the matrix estimate to
the rank-one tensor of the two weighted input arrays. All three
finite summation sets are arbitrary.
-/

@[expose] public section
noncomputable section
open Finset
namespace Vacuum.Fixed.Zonal

theorem schur {I J : Type*} (s : Finset I) (t : Finset J) (f : I → ℝ) (m : I → J → ℝ)
    {A : ℝ} (ha : 0 ≤ A) (hr : ∀ j, ∑ i ∈ s, |m i j| ≤ A)
    (hc : ∀ i, ∑ j ∈ t, |m i j| ≤ A) :
    (∑ j ∈ t, (∑ i ∈ s, m i j * f i)^2) ≤ A^2 * ∑ i ∈ s, f i^2 := by
  have hw (j : J) :
      (∑ i ∈ s, m i j * f i)^2 ≤ A * ∑ i ∈ s, |m i j| * f i^2 := by
    have hp (i) : 0 ≤ |m i j| * f i^2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    exact (sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => m i j*f i) (f := fun i => |m i j|)
      (g := fun i => |m i j| * f i^2) (fun _ _ => abs_nonneg _) (fun i _ => hp i)
      (fun i _ => by rw [mul_pow,← mul_assoc,← sq,sq_abs])).trans
        (mul_le_mul_of_nonneg_right (hr j) (sum_nonneg (fun i _ => hp i)))
  apply (sum_le_sum (fun j _ => hw j)).trans
  rw [← mul_sum,sum_comm,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

def output (K : Symbol) (s t : Finset ℕ) (u v : Coeff) (l : ℕ) :=
  ∑ i ∈ s, ∑ j ∈ t, K i j l * (u i*v j)

theorem coeff_partial (s : Finset ℕ) (v : Coeff) : ∑ i ∈ s, v i^2 ≤ ‖v‖^2 := by
  rw [← (norm_sum v).tsum_eq]
  exact (norm_sum v).summable.sum_le_tsum _ fun _ _ => sq_nonneg _

theorem pair_partial (s t : Finset ℕ) (u v : Coeff) :
    ∑ e ∈ s ×ˢ t, (u e.1 * v e.2)^2 ≤ (‖u‖*‖v‖)^2 := by
  rw [sum_product,mul_pow]
  simp_rw [mul_pow,← mul_sum,← sum_mul]
  exact mul_le_mul (coeff_partial _ _) (coeff_partial _ _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem Localized.output_bound {K : Symbol} {A : ℝ} (h : Localized K A)
    (s t L : Finset ℕ) (u v : Coeff) :
    ∑ l ∈ L, output K s t u v l^2 ≤ (rowBound A * (‖u‖ * ‖v‖)) ^ 2 := by
  have he := schur (s ×ˢ t) L (fun e => u e.1 * v e.2) (fun e l => K e.1 e.2 l)
    (rowBound_nonneg h.nonneg) (h.row s t) (fun e => h.column L e.1 e.2)
  have hs := he.trans (mul_le_mul_of_nonneg_left (pair_partial s t u v) (sq_nonneg _))
  simp_rw [sum_product] at hs
  rw [mul_pow]
  exact hs

def productBound (k : ℕ) (C : ℝ) := rowBound (kernelScale C k)

theorem productBound_nonneg (k : ℕ) {C : ℝ} (hc : 0 ≤ C) : 0 ≤ productBound k C :=
  rowBound_nonneg (mul_nonneg hc (by positivity))

end Vacuum.Fixed.Zonal
