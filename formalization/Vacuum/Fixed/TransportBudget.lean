module

public import Vacuum.Fixed.TransportBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One transport budget for a fixed cutoff and one smooth seed

All constants here are chosen before the expansion radius or
amplitude. The actual cutoff may be smooth without being analytic.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace Vacuum.Fixed.Zonal.Change
open Meridian

variable {k l : ℕ} {z : Coeff} {u : Twist} {a : ℝ → ℝ}

theorem seed_test (h : Cutoff a) : Test (seed a).B := by
  obtain ⟨x,hx⟩ := h.target 0
  refine ⟨?_,(hx.regular.even hx.odd).2⟩
  have h₁ := smooth_deriv h.beta_smooth
  have h₂ := smooth_deriv h₁
  have h₃ := smooth_deriv h₂
  unfold Twist.B
  dsimp only [seed,smoothTwist,R]
  fun_prop

theorem high_test (l : ℕ) (hz : Target k z u) (hu : Test u.B) :
    ∃ f, Test f ∧ Represents k (seedHigh l z) f := by
  obtain ⟨f,hf,hv⟩ := band_test k (low (l/2+1) (roundB z))
  exact ⟨_,hu.sub hf,(hz.regular.roundB_represents hz.curl).sub hv
    hz.regular.b_cont hf.smooth.continuous.continuousOn⟩

structure Budget (k l : ℕ) (z : Coeff) (K : ℝ) : Prop where
  pos : 0 < K
  labels : ∀ a : Axis k, ∀ r e, InverseAt k a r e → CompositionControl k (l/2) r e (K*a.d)
  high : ∀ a : Axis k, ∀ r (T : Charts), InverseAt k a r T.back → ∀ ε : ℝ, 0 ≤ ε →
    T.TargetBound (l/2) (ε • z) (K*a.d) ((1+‖z‖)*ε)

theorem budget (l : ℕ) (hk : 15 ≤ k) (hz : Target k z u) (hu : Test u.B) :
    ∃ K, Budget k l z K := by
  obtain ⟨f,hf,hv⟩ := high_test l hz hu
  obtain ⟨A,ha,h₁⟩ := band_transport (l/2+1) hk
  obtain ⟨B,hb,h₂⟩ := hf.transport hk hv
  let K := 1 + A + B + |relabelBudget k (l/2)|
  have hp : 0 < K := by unfold K; positivity
  have hA : A ≤ K := by unfold K; linarith [abs_nonneg (relabelBudget k (l/2))]
  have hB : B ≤ K := by unfold K; linarith [abs_nonneg (relabelBudget k (l/2))]
  have hC : relabelBudget k (l/2) ≤ K := by unfold K; linarith [le_abs_self (relabelBudget k (l/2))]
  refine ⟨K,hp,?_,?_⟩
  · intro p r e he
    refine ⟨he.regular,⟨p.d,p.nonneg,he.motion,mul_le_mul_of_nonneg_right hC p.nonneg⟩,?_⟩
    intro v
    exact (h₁ p r e he v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA p.nonneg) (norm_nonneg _))
  intro p r T he ε hε
  change ‖T.back (seedHigh l (ε • z)) - seedHigh l (ε • z)‖ ≤ _
  rw [seedHigh_smul,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hε,mul_comm]
  exact mul_le_mul ((h₂ p r _ he).trans (mul_le_mul_of_nonneg_right hB p.nonneg))
    ((one_mul ε).symm.le.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg z)) hε)) hε (mul_nonneg hp.le p.nonneg)

end Vacuum.Fixed.Zonal.Change
