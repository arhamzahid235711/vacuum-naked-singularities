module

public import Vacuum.Fixed.DividedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangularity of the regular quotients

Polynomial division at any height realizes the smooth divided
difference exactly, including at the division point.
-/

@[expose] public section
noncomputable section
open Set Polynomial
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change

def DegreeLE (n : ℕ) (f : ℝ → ℝ) := ∃ p : ℝ[X], p.natDegree ≤ n ∧ f = fun t => p.eval t

namespace DegreeLE
variable {n : ℕ} {f : ℝ → ℝ}

theorem vanish (h : DegreeLE n f) {j : ℕ} (hj : n < j) : moment f j = 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  exact moment_polynomial (lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr (hp.trans_lt hj)))

theorem scale (h : DegreeLE n f) (c : ℝ) : DegreeLE n (fun t => c*f t) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨c • p,(natDegree_smul_le _ _).trans hp,by simp [eval_smul]⟩

theorem deriv_le (h : DegreeLE n f) : DegreeLE n (deriv f) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨derivative p,(natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans hp),funext fun t => (p.hasDerivAt t).deriv⟩

theorem divided_le (h : DegreeLE n f) (b : ℝ) : DegreeLE n (divided b f) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := b)
  refine ⟨q,?_,eq_off (b := b) (divided_smooth b (polynomial_smooth p)).continuous
    q.continuous ?_⟩
  · by_cases hz : q = 0
    · simp [hz]
    have hu : p - C (p.eval b) ≠ 0 := hq.symm ▸ mul_ne_zero (X_sub_C_ne_zero _) hz
    have hd : q ∣ p - C (p.eval b) := ⟨_,hq.trans (mul_comm _ _)⟩
    exact (natDegree_le_of_dvd hd hu).trans
      ((natDegree_sub_le _ _).trans (max_le hp (by simp)))
  intro t ht
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  rw [divided_id (polynomial_smooth p)]
  simpa only [eval_sub,eval_mul,eval_C,eval_X] using congrArg (eval t) hq

theorem D_le (h : DegreeLE n f) (ht : Test f) : DegreeLE n (D f) := by
  have hu := (h.deriv_le.divided_le 0).scale (1/2)
  have he : D f = fun t => 1/2*divided 0 (deriv f) t := by
    refine eq_off (b := 0) ht.derivative.smooth.continuous
      (continuous_const.mul (divided_smooth 0 (smooth_deriv ht.smooth)).continuous) ?_
    intro t hn
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hn)
    rw [ht.identity]
    have hd := divided_id (smooth_deriv ht.smooth) 0 t
    rw [sub_zero,ht.zero_slope,sub_zero] at hd
    rw [← hd]
    ring
  rwa [he]

theorem equator_le (h : DegreeLE n f) : DegreeLE n (equator f) :=
  (h.divided_le 0).divided_le 0

theorem pole_le (h : DegreeLE n f) : DegreeLE n (pole f) :=
  (h.divided_le 1).divided_le (-1)

end DegreeLE
end Vacuum.Fixed.Zonal.Change
