module

public import Vacuum.Fixed.DividedTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev bounds for divided differences

All constants are independent of the order and of the test
profile. The two lost orders are measured in the round norm.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change

variable {m : ℕ} {f : ℝ → ℝ} {a : ℝ} {T : (ℝ → ℝ) → ℝ → ℝ}

theorem Hardy.estimate (h : Hardy T) (hf : Test f) (he : Estimate (m+2) f a) :
    Estimate m (T f) (4*a) := by
  have ht := h.smooth hf
  have h₀ := (smooth_laplace hf.smooth).2.lower he
  have ha := he.nonneg
  let w (i : ℕ) := (freq i ^ m)^2
  have hw : Monotone w := fun _ _ hij => pow_le_pow_left₀ (pow_pos (freq_pos _) _).le
    (pow_le_pow_left₀ (freq_pos _).le (freq_mono hij) _) _
  let y (i : ℕ) := 16 * mass (radialLaplace f) i
  have hy : HasSum y (16 * pair (radialLaplace f) (radialLaplace f)) :=
    hf.lap.mass_sum.mul_left _
  have hu (i) : w i * y i = 16 * weighted m (radialLaplace f) i ^ 2 := by
    unfold w y mass weighted
    ring
  have hv (L : Finset ℕ) : ∑ i ∈ L, w i*y i ≤ (4*a)^2 := by
    simp_rw [hu]
    rw [← Finset.mul_sum]
    linarith only [h₀.partial_bound L]
  have hs := summable_of_sum_le (f := fun i => w i*y i)
    (fun i => by change 0 ≤ w i*y i; rw [hu]; positivity) hv
  have hb (n : ℕ) : tail (mass (T f)) n ≤ tail y n := by
    unfold y tail
    rw [tsum_mul_left]
    exact h.tail_bound hf n
  apply Estimate.of_partial ht.smooth.continuous.continuousOn ht.even (by positivity)
  intro L
  have hh := weighted_tail ht.mass_sum.summable hy.summable (fun _ => sq_nonneg _)
    (fun _ => mul_nonneg (by norm_num) (sq_nonneg _)) (fun _ => sq_nonneg _) hw hs hb L
  simpa only [weighted,mul_pow,w,mass] using hh.trans (hs.tsum_le_of_sum_le hv)

theorem Test.D_bound (h : Test f) (he : Estimate (m+2) f a) :
    Estimate m (D f) (4*a) := D_hardy.estimate h he

theorem Test.equator_bound (h : Test f) (he : Estimate (m+2) f a) :
    Estimate m (equator f) (4*a) := equator_hardy.estimate h he

theorem Test.pole_bound (h : Test f) (he : Estimate (m+2) f a) :
    Estimate m (pole f) (4*a) := pole_hardy.estimate h he

end Vacuum.Fixed.Zonal.Change
