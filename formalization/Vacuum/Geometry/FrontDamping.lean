module

public import Vacuum.Geometry.OriginLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted scalar identity for the two exact damping coefficients
on the shifted null front. p=1 for the outgoing shape and p=2 for
the compensated trace gradient. The power 2p+1 leaves a strict
factor one half on the squared energy at the next dyadic seam. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

def weighted (p : ℕ) (F : Scalar) (x : Vec) :=
  x 1 ^ (2*p+1) * normSq (F x)

def damped (p : ℕ) (E : Tetrad) (F : Scalar) (x : Vec) :=
  D (E 1 x) F x + ↑(((p:ℝ)+1) / x 1) * F x

def production (p : ℕ) (E : Tetrad) (F : Scalar) (x : Vec) :=
  max (D (E 1 x) (weighted p F) x) 0

variable {E : Tetrad} {F : Scalar} {x : Vec} {v : ℝ}

theorem clock_power (n : ℕ) (x a : Vec) (ha : a 1 = 1) :
    D a (fun y : Vec => y 1 ^ (n+1)) x = ((n:ℝ)+1) * x 1^n := by
  have he := DFunLike.congr_fun (((coord 1).hasFDerivAt (x:=x)).pow (n+1)).fderiv a
  exact he.trans (by simp [ha,nsmul_eq_mul])

theorem local_completion (p : ℕ) (a b : ℂ) (hv : 0 < v) :
    ((2*(p:ℝ)+1)*normSq a + v*(2*(conj a*b).re)) +
      normSq (↑v*b + ↑(p:ℝ)*a) =
    v^2 * normSq (b + ↑(((p:ℝ)+1)/v)*a) := by
  simp only [normSq_apply,add_re,add_im,mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im]
  field_simp
  ring

theorem weighted_reg (p : ℕ) (hf : ContDiffAt ℝ 1 F x) :
    ContDiffAt ℝ 1 (weighted p F) x := by
  have hr := reCLM.contDiff.contDiffAt.comp x hf
  have hi := imCLM.contDiff.contDiffAt.comp x hf
  unfold weighted
  simp only [normSq_apply]
  exact (((coord 1).contDiff.contDiffAt).pow _).mul ((hr.mul hr).add (hi.mul hi))

theorem damping (p : ℕ) (hf : DifferentiableAt ℝ F x)
    (he : E 1 x 1 = 1) (hv : 0 < x 1) :
    D (E 1 x) (weighted p F) x +
      x 1 ^ (2*p) * normSq (↑(x 1) * D (E 1 x) F x + ↑(p:ℝ) * F x) =
      x 1 ^ (2*p+2) * normSq (damped p E F x) := by
  have ht : DifferentiableAt ℝ (fun y : Vec => y 1^(2*p+1)) x :=
    (coord_diff x 1).pow _
  unfold weighted damped
  rw [D_product ht (square_diff hf),clock_power (2*p) _ _ he,D_square hf,pow_succ,
    pow_add]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linear_combination x 1^(2*p) * local_completion p (F x) (D (E 1 x) F x) hv

theorem production_bound (p : ℕ) (hf : DifferentiableAt ℝ F x)
    (he : E 1 x 1 = 1) (hv : x 1 ∈ doubled) :
    production p E F x ≤ 2 ^ (2*p+2) * normSq (damped p E F x) := by
  have hp := zero_lt_one.trans_le hv.1
  have ht := damping p hf he hp
  have hh := normSq_nonneg (damped p E F x)
  apply max_le _ (by positivity)
  exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hp.le _) (normSq_nonneg _))).trans
    (ht.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hv.2 _) hh))

end Vacuum.Geometry.Spin.Spherical.Round.Front
