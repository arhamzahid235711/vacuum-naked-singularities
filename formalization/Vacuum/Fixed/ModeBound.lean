module

public import Vacuum.Fixed.NormZonal
public import Vacuum.Fixed.Parity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The endpoint maximum of a zonal mode

The energy of the Legendre equation has derivative 2t times the
squared slope. Reflection then controls the entire closed interval
by the endpoint value.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal
open Meridian

def modeEnergy (n : ℕ) (t : ℝ) :=
  level n * (wave n t)^2 + (R t * slope n t) * slope n t

theorem modeEnergy_deriv (n : ℕ) (t : ℝ) (ht : t ∈ strip) :
    HasDerivAt (modeEnergy n) (2*t*(slope n t)^2) t := by
  let a := (Polynomial.derivative (Polynomial.derivative (leg n))).eval t
  have hs : HasDerivAt (slope n) a t := (Polynomial.derivative (leg n)).hasDerivAt t
  have hd := (wave_laplace n).second t ht
  have he := hd.unique ((radius_deriv t).fun_mul hs)
  unfold modeEnergy
  convert (((dwave n t).fun_pow 2).const_mul (level n)).fun_add (hd.fun_mul hs) using 1
  norm_num
  linear_combination slope n t * he

theorem modeEnergy_max (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    modeEnergy n t ≤ level n * (n.factorial:ℝ)^2 := by
  have hc : ContinuousOn (modeEnergy n) heights := by
    have h₀ := wave_cont n
    have h₁ := slope_cont n
    have hr := radius_cont
    unfold modeEnergy
    fun_prop
  have hm : MonotoneOn (modeEnergy n) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 2*x*(slope n x)^2)
      (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left (by norm_num)))
    · rw [interior_Icc]
      exact fun x hx => (modeEnergy_deriv n x ⟨by linarith [hx.1],hx.2⟩).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      exact mul_nonneg (by linarith [hx.1]) (sq_nonneg _)
  have he := hm ht (right_mem_Icc.mpr zero_le_one) ht.2
  simpa [modeEnergy,R,wave,leg_one] using he

theorem wave_bound_pos (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |wave n t| ≤ (n.factorial:ℝ) := by
  cases n with
  | zero => simp [wave,leg]
  | succ n =>
    have hl : 0 < level (n+1) := by unfold level; positivity
    have hr : 0 ≤ R t := radius_nonneg (by rw [abs_of_nonneg ht.1]; exact ht.2)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply le_of_mul_le_mul_left _ hl
    exact (le_add_of_nonneg_right (show 0 ≤ R t * slope (n+1) t * slope (n+1) t by
      rw [mul_assoc]; exact mul_nonneg hr (mul_self_nonneg _))).trans
        (modeEnergy_max (n+1) t ht)

theorem wave_bound (n : ℕ) (t : ℝ) (ht : t ∈ heights) :
    |wave n t| ≤ (n.factorial:ℝ) := by
  rcases le_total 0 t with h|h
  · exact wave_bound_pos n t ⟨h,ht.2⟩
  have he := wave_bound_pos n (-t) ⟨neg_nonneg.mpr h,by linarith [ht.1]⟩
  simpa only [parity,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using he

theorem mode_bound (n : ℕ) (t : ℝ) (ht : t ∈ heights) :
    |mode n t| ≤ (n:ℝ) + 1 := by
  rw [mode,abs_mul,abs_of_pos (inv_pos.mpr (size_pos n)),inv_mul_le_iff₀ (size_pos n),mul_comm]
  exact (wave_bound n t ht).trans (unit_scale_bound n)

end Vacuum.Fixed.Zonal
