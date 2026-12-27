module

public import Vacuum.Geometry.FrontRecovery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The apparent shift divergence on the large square is controlled
by first derivatives on the two unit squares only. The loss factor is
a constant of fixed smooth maps on a compact set, not a solution norm. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology

def Slow (Y : Point → Point) (z : Point) (B : ℝ) :=
  ‖Y z‖ ≤ B ∧ ∀ i, ‖D (dir i) Y z‖ ≤ B

variable {S : Set Point} {Y Φ : Point → Point} {A : Point → Point →L[ℝ] Point}
    {B : ℝ} {z : Point}

theorem Slow.derivative (h : Slow Y z B) (a : Point) :
    ‖D a Y z‖ ≤ 2 * ‖a‖ * B := by
  have ht : a = a 0 • dir 0 + a 1 • dir 1 := by
    ext i
    fin_cases i <;> simp [dir]
  have hd : D a Y z = a 0 • D (dir 0) Y z + a 1 • D (dir 1) Y z := by
    conv_lhs => rw [ht]
    simp [D]
  rw [hd,two_mul,add_mul]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul (norm_le_pi_norm _ _) (h.2 _) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_le_pi_norm _ _) (h.2 _) (norm_nonneg _) (norm_nonneg _))

def pull (A : Point → Point →L[ℝ] Point) (Φ Y : Point → Point) (z : Point) :=
  A z (Y (Φ z))

def costFactor (A : Point → Point →L[ℝ] Point) (Φ : Point → Point) (i : Fin 2)
    (z : Point) := ‖D (dir i) A z‖ + ‖A z‖ * (2 * ‖D (dir i) Φ z‖)

theorem cost_cont (i : Fin 2) (ha : ContDiffAt ℝ 1 A z) (hp : ContDiffAt ℝ 1 Φ z) :
    ContinuousAt (costFactor A Φ i) z := by
  have hd := continuousAt_const (x:=z) (y:=dir i)
  exact ((ha.continuousAt_fderiv one_ne_zero).clm_apply hd).norm.add
    (ha.continuousAt.norm.mul (continuousAt_const.mul
      ((hp.continuousAt_fderiv one_ne_zero).clm_apply hd).norm))

theorem pull_derivative (i : Fin 2) (ha : ContDiffAt ℝ 1 A z)
    (hp : ContDiffAt ℝ 1 Φ z) (hy : DifferentiableAt ℝ Y (Φ z))
    (h : Slow Y (Φ z) B) :
    D (dir i) (pull A Φ Y) z i ≤ costFactor A Φ i z * B := by
  have ht := hp.differentiableAt one_ne_zero
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  apply (norm_le_pi_norm (D (dir i) (pull A Φ Y) z) i).trans
  change ‖D _ (fun t => A t ((Y ∘ Φ) t)) _‖ ≤ _
  rw [D_apply _ (ha.differentiableAt one_ne_zero) (hy.comp z ht), D_comp _ hy ht,
    costFactor,add_mul,mul_assoc,Function.comp_apply]
  apply (norm_add_le ..).trans
  exact add_le_add (((D (dir i) A z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _)))
    (((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.derivative _) (norm_nonneg _)))

theorem pull_bound (hs : IsCompact S) (ha : ∀ z ∈ S, ContDiffAt ℝ 1 A z)
    (hp : ∀ z ∈ S, ContDiffAt ℝ 1 Φ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ B Y, DifferentiableAt ℝ Y (Φ z) →
      Slow Y (Φ z) B → div (pull A Φ Y) z ≤ C*B := by
  have hc : ContinuousOn (fun z => costFactor A Φ 0 z + costFactor A Φ 1 z) S :=
    fun _ hz => ((cost_cont 0 (ha _ hz) (hp _ hz)).add
      (cost_cont 1 (ha _ hz) (hp _ hz))).continuousWithinAt
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨|C|,abs_nonneg _,fun z hz B Y hy h => ?_⟩
  rw [div,Fin.sum_univ_two]
  apply (add_le_add (pull_derivative 0 (ha _ hz) (hp _ hz) hy h)
    (pull_derivative 1 (ha _ hz) (hp _ hz) hy h)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans h.1)
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hC _ hz).trans (le_abs_self _))

end Vacuum.Geometry.Spin.Spherical.Round.Front
