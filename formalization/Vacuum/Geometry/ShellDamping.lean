module

public import Vacuum.Geometry.ShellJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The model sign in MS-2d, with explicit constants. The corrected
entry is retained in the dissipative N flux. Its discrepancy in the
undifferentiated terms is absorbed by the uncorrected v flux.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Shell

open Complex

theorem correction_difference (a b : ℂ) :
    |normSq (a-b)-normSq a| ≤ normSq a/256+257*normSq b := by
  rw [abs_le]
  simp only [normSq_apply,sub_re,sub_im]
  constructor
  · nlinarith [sq_nonneg (a.re-256*b.re),sq_nonneg (a.im-256*b.im),
      sq_nonneg b.re,sq_nonneg b.im]
  · nlinarith [sq_nonneg (a.re+256*b.re),sq_nonneg (a.im+256*b.im)]

theorem square_sum_bound (a b : ℂ) : normSq a ≤ 2*normSq (a-b)+2*normSq b := by
  simp only [normSq_apply,sub_re,sub_im]
  nlinarith [sq_nonneg (a.re-2*b.re),sq_nonneg (a.im-2*b.im)]

variable {s : ℝ} {U : Polar}

theorem correction_estimate (h : Band s) (hr : (1-s)*U.ρ=1) (Y : Pack) (P : ℂ) :
    H s * correctionCost s 1 U.ρ Y P ≤ normSq (Y 2)/16+4096*normSq P := by
  have he : |H s * (4*s + 4*U.ρ*(2*s^2+1^2))| ≤ 14 := by
    have hb : |4*s + 4*U.ρ*(2*s^2+1^2)| ≤ 12 := by
      have ha := abs_le.mp h.unit
      have hp := h.polar_ratio hr
      rw [abs_le]
      constructor
      · nlinarith [ha.1,hp.1,mul_nonneg hp.1.le (sq_nonneg s)]
      · rcases le_total s 0 with hs|hs
        · have hh : U.ρ ≤ 1 := by nlinarith [hp.1]
          nlinarith [h.sq_upper,mul_le_mul_of_nonneg_right hh (sq_nonneg s)]
        · have hh : s^2 ≤ 1/9 := by nlinarith [h.upper]
          nlinarith [h.upper,hp.2,mul_le_mul_of_nonneg_right hp.2 (sq_nonneg s)]
    rw [abs_mul,abs_of_nonneg (by linarith [h.H_range.1] : 0 ≤ H s)]
    exact (mul_le_mul h.H_range.2 hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  unfold correctionCost
  rw [← mul_assoc]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul he (correction_difference (Y 2) P) (abs_nonneg _) (by norm_num)).trans
  linarith [normSq_nonneg (Y 2),normSq_nonneg P]

namespace Cutoff

variable (C : Cutoff)

def dissipation (s : ℝ) (Y : Pack) (P : ℂ) :=
  vFlux (C.k s) Y + singular s * uFlux (C.k s) Y P

theorem v_nonneg (s : ℝ) (Y : Pack) : 0 ≤ vFlux (C.k s) Y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (C.k_nonneg _ _) (normSq_nonneg _)

theorem u_nonneg (s : ℝ) (Y : Pack) (P : ℂ) : 0 ≤ uFlux (C.k s) Y P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (C.k_nonneg _ _) (normSq_nonneg _)

theorem dissipation_nonneg (s : ℝ) (Y : Pack) (P : ℂ) : 0 ≤ C.dissipation s Y P :=
  add_nonneg (C.v_nonneg _ _) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (C.u_nonneg _ _ _))

theorem v_lower (s : ℝ) (Y : Pack) :
    (s^2+C.increment s)*normSq (Y 0)+normSq (Y 1)+normSq (Y 2)+normSq (Y 3) ≤
      vFlux (C.k s) Y := by
  rw [k,conformal_vFlux]
  nlinarith [normSq_nonneg (Y 2),mul_nonneg (sq_nonneg s) (normSq_nonneg (Y 1)),
    mul_nonneg (sq_nonneg s) (normSq_nonneg (Y 2))]

theorem v_second (s : ℝ) (Y : Pack) : normSq (Y 2) ≤ vFlux (C.k s) Y := by
  have he := mul_nonneg (add_nonneg (sq_nonneg s) (C.inc_ge s)) (normSq_nonneg (Y 0))
  linarith [C.v_lower s Y,normSq_nonneg (Y 1),normSq_nonneg (Y 3)]

theorem u_lower (s : ℝ) (Y : Pack) (P : ℂ) :
    normSq (Y 2-P)+normSq (Y 3)+normSq (Y 4) ≤ uFlux (C.k s) Y P := by
  rw [k,conformal_uFlux]
  have he := mul_nonneg (add_nonneg (sq_nonneg s) (C.inc_ge s)) (normSq_nonneg (Y 1))
  nlinarith [normSq_nonneg (Y 3),mul_nonneg (sq_nonneg s) (normSq_nonneg (Y 2-P)),
    mul_nonneg (sq_nonneg s) (normSq_nonneg (Y 3))]

theorem derivative_cost (h : Band s) (hr : (1-s)*U.ρ=1) (Y : Pack) :
    H s * ((2*C.increment s-s*C.derivative s)*normSq (Y 0) +
      (C.derivative s + 6*U.ρ*C.increment s)*normSq (Y 1)) ≤
      (13/16)*vFlux (C.k s) Y := by
  have h₀ := mul_le_mul_of_nonneg_right (C.L_bound h) (normSq_nonneg (Y 0))
  have h₁ := mul_le_mul_of_nonneg_right (C.N_bound h hr) (normSq_nonneg (Y 1))
  have hd := add_le_add h₀ h₁
  have hs := mul_le_mul_of_nonneg_left hd (by linarith [h.H_range.1] : 0 ≤ H s)
  apply hs.trans
  have hp := C.inc_ge s
  have ha := normSq_nonneg (Y 0)
  have hb := normSq_nonneg (Y 1)
  apply (mul_le_mul_of_nonneg_right h.H_range.2 (by positivity)).trans
  linarith [C.v_lower s Y, mul_nonneg (add_nonneg (sq_nonneg s) hp) ha,
    normSq_nonneg (Y 2),normSq_nonneg (Y 3)]

/-- A scale-independent signed inequality with the actual pair-1
correction. The term 4096|P|² has no singular weight. -/
theorem model_damping (h : Band s) (hr : (1-s)*U.ρ=1) (Y : Pack) (P : ℂ) :
    modelBulk (C.baseJet s) U Y P ≤
      -(1/64)*C.dissipation s Y P + 4096*normSq P := by
  unfold baseJet
  rw [normalized_bulk _ _ _ _ _ _ _ _ U hr]
  change H s * _ + (-H s - s*dH s) * vFlux (C.k s) Y + dH s * uFlux (C.k s) Y P ≤ _
  have ha := mul_le_mul_of_nonneg_right h.multiplierL (C.v_nonneg s Y)
  have hb := C.derivative_cost h hr Y
  have hc := correction_estimate h hr Y P
  unfold dH at ha
  unfold dH dissipation
  linarith only [ha,hb,hc,C.v_second s Y,C.v_nonneg s Y]

end Cutoff
end Vacuum.Geometry.Spin.Shell
