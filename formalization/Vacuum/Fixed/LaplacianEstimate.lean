module

public import Vacuum.Fixed.MovingOrder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary elliptic induction on the meridian

The order shift is exactly two because the squared frequency is
one plus the corresponding Laplace eigenvalue.
-/

@[expose] public section
noncomputable section
open Set Real
namespace Vacuum.Fixed.Zonal
open Meridian

variable {f u p q w z : ℝ → ℝ} {m : ℕ} {a : ℝ}

theorem Estimate.l2 (hc : ContinuousOn f heights) (hi : Invariant f)
    (ha : 0 ≤ a) (hb : ∀ t ∈ heights, |f t| ≤ a) : Estimate 0 f (√(4*π)*a) := by
  obtain ⟨x,hx⟩ := l2_record hc
  refine ⟨hc,hi,x,hx,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have he (i) : x i = moment f (2*i) := by simpa using hx.coordinate i
  rw [even_norm hc (moment_odd hi) he,mul_pow,Real.sq_sqrt (by positivity)]
  exact pair_small hc hb

namespace Laplace
theorem sub (h : Laplace f p w) (g : Laplace u q z) :
    Laplace (fun t => f t-u t) (fun t => p t-q t) (fun t => w t-z t) := by
  refine ⟨h.val.sub g.val,h.slope.sub g.slope,h.lap.sub g.lap,
    fun _ ht => (h.first _ ht).fun_sub (g.first _ ht),?_⟩
  intro t ht
  simp_rw [mul_sub]
  exact (h.second _ ht).fun_sub (g.second _ ht)

theorem invariant (h : Laplace f p w) (hi : Invariant f) : Invariant w := by
  have h₀ : Reflects 1 f := fun t ht => by rw [one_mul,hi t ht]
  have h₁ := h₀.derivative h.slope h.first
  have h₂ : Reflects (-1) (fun t => R t*p t) := by
    intro t ht
    dsimp only [R]
    rw [h₁ t ht,neg_sq]
    ring
  have h₃ := h₂.derivative h.lap h.second
  intro t ht
  rw [h₃ t ht,neg_neg,one_mul]

theorem lift (h : Laplace f p w) (hi : Invariant f)
    (he : Estimate m (fun t => f t - w t) a) : Estimate (m+2) f a := by
  obtain ⟨x,hx,hb⟩ := he.coeff
  refine ⟨h.val,hi,x,represents_iff.mpr ?_,hb⟩
  intro i
  rw [hx.coordinate,moment_sub h.val h.lap,h.moment_eq,level_even,pow_add,freq_sq]
  ring

theorem lower (h : Laplace f p w) (he : Estimate (m+2) f a) : Estimate m w a := by
  apply Estimate.of_partial h.lap (h.invariant he.invariant) he.nonneg
  intro L
  apply le_trans _ (he.partial_bound L)
  apply Finset.sum_le_sum
  intro i _
  rw [weighted,weighted,h.moment_eq,level_even,pow_add,freq_sq,← mul_assoc,
    mul_pow,mul_pow,mul_pow,mul_pow,neg_sq]
  have hp := eigen_nonneg i
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (le_add_of_nonneg_left zero_le_one) _) (sq_nonneg _)) (sq_nonneg _)

end Laplace
end Vacuum.Fixed.Zonal
