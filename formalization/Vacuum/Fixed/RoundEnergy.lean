module

public import Vacuum.Fixed.PrimitiveChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inhomogeneous order-one norm on the closed meridian

Polarization and the divergence identity for the meridian give
the exact sum of the two physical energies.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change
open Meridian

def gradientMass (p : ℝ → ℝ) := pair p (fun t => R t*p t)

variable {f p w : ℝ → ℝ} {m : ℕ} {A B : ℝ}

theorem zero_sum (hc : ContinuousOn f heights) (hi : Invariant f) :
    HasSum (fun i => weighted 0 f i ^ 2) (pair f f) := by
  simpa only [weighted,pow_zero,one_mul] using even_sum hc (moment_odd hi)

theorem one_sum (h : Laplace f p w) (hi : Invariant f) :
    HasSum (fun i => weighted 1 f i ^ 2) (pair f f+gradientMass p) := by
  have hw := h.invariant hi
  have hs : Invariant (fun t => f t-w t) := by
    intro t ht
    dsimp only
    rw [hi t ht,hw t ht]
  have he := (((even_sum h.val (moment_odd hi)).sub (even_sum h.lap (moment_odd hw))).add
    (even_sum (h.val.fun_sub h.lap) (moment_odd hs))).mul_left (1/2)
  have hp : pair f f + gradientMass p =
      1/2*(pair f f-pair w w + pair (fun t => f t-w t) (fun t => f t-w t)) := by
    rw [pair_sub h.val h.lap (h.val.fun_sub h.lap),swap f (fun t => f t-w t),
      swap w (fun t => f t-w t),pair_sub h.val h.lap h.val,pair_sub h.val h.lap h.lap,
      swap w f,h.energy]
    unfold gradientMass
    ring
  rw [hp]
  refine he.congr_fun ?_
  intro i
  rw [weighted,pow_one,mul_pow,freq_sq,moment_sub h.val h.lap,h.moment_eq,level_even]
  ring

theorem total_le (h : Estimate m f A) (hs : HasSum (fun i => weighted m f i ^ 2) B) :
    B ≤ A^2 := by
  rw [← hs.tsum_eq]
  exact hs.summable.tsum_le_of_sum_le h.partial_bound

theorem of_total (hc : ContinuousOn f heights) (hi : Invariant f) (ha : 0 ≤ A)
    (hs : HasSum (fun i => weighted m f i ^ 2) B) (hb : B ≤ A^2) : Estimate m f A := by
  apply Estimate.of_partial hc hi ha
  intro L
  exact ((hs.summable.sum_le_tsum L (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq).trans hb

end Vacuum.Fixed.Zonal.Change
