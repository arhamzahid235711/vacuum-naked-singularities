module

public import Vacuum.Cap.CorrectionDifference
import Mathlib.Tactic.LinearCombination

/-! Normal derivative of the corrected product. The unweighted W₀
disappears after the conormal factor u is restored. The two weak shape
factors cost the integrable square |s|^(-2/3). -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex
open scoped ComplexConjugate

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {U : Polar} {A s ε : ℝ}

theorem correction_normal (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (correction M E) x =
      -(Cbar M E x * W M E x 0) -
      3*(onBarM M E x Coefficients.B * correction M E x) - cubic M E x := by
  have he := h.correction_identity hv
  rw [h.mixed_split] at he
  simp only [h.Bbar_entry,correction,cubic,← mul_conj] at he ⊢
  linear_combination -he

theorem full_incoming (hc : ChartAt M E (coord 0) (coord 1) x) (hv : 1 ≤ x 1)
    (hr : (x 1-x 0)*U.ρ=1)
    (h : Small M E (coord 0) (coord 1) x U ε) (he : ε^2 ≤ 1) :
    normSq (onBarM M E x Coefficients.B) ≤ 8 * weak (x 0/x 1) := by
  have hr' := hc.band.polar_ratio (hc.rescaled_radius hr)
  change 0 < x 1 * U.ρ ∧ x 1 * U.ρ ≤ 3/2 at hr'
  have hx : 0 < U.ρ := pos_of_mul_pos_right hr'.1 (zero_le_one.trans hv)
  have hu : U.ρ ≤ 3/2 := (le_mul_of_one_le_left hx.le hv).trans hr'.2
  have hU : normSq (↑U.ρ : ℂ) ≤ 3 := by
    rw [normSq_ofReal]
    nlinarith
  have hb := scaled_power hc.positive h.Bbar
  rw [show -(1/6:ℝ)*2 = -(1/3) by norm_num] at hb
  have hb' : normSq (onBarM M E x Coefficients.B + ↑U.ρ) ≤ weak (x 0/x 1) :=
    hb.trans (mul_le_of_le_one_left (weak_nonneg _) ((amp_le ε hv).trans he))
  have hk := norm_sub (onBarM M E x Coefficients.B + ↑U.ρ) (↑U.ρ : ℂ)
  rw [add_sub_cancel_right] at hk
  have hw : 1 ≤ weak (x 0/x 1) := weak_large hc.band
  linarith only [hk,hb',hw,hU]

theorem dBbar (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) :
    normSq (onBarM M E x Coefficients.B - onBarM N F x Coefficients.B) ≤ A*weak s := by
  simpa only [gap,deviations,add_sub_add_right_eq_sub] using d.Bbar

theorem correction_small (h : Shape M E x s ε) (he : ε^2 ≤ 1) :
    normSq (correction M E x) ≤ ε^2 * weak s := by
  rw [correction,normSq_mul]
  exact (mul_le_of_le_one_left (normSq_nonneg _) (h.outgoing.trans he)).trans h.incoming

private theorem triple_difference (hs : Band s) (h : Shape M E x s ε) (g : Shape N F x s ε)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s)
    (hb : normSq (onBarM N F x Coefficients.B) ≤ 8*weak s) (he : ε^2 ≤ 1) :
    normSq (onBarM M E x Coefficients.B * correction M E x -
      onBarM N F x Coefficients.B * correction N F x) ≤ 66*ε^2*A*envelope s := by
  have hw := weak_nonneg s
  have ha := d.nonneg
  have h₁ := mul_le_mul (dBbar d) (correction_small h he) (normSq_nonneg _) (by positivity)
  have h₂ := mul_le_mul hb (correction_bound h g d) (normSq_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (weak_sq hs) (show 0 ≤ 66*ε^2*A by positivity)
  have hk := norm_add
    ((onBarM M E x Coefficients.B - onBarM N F x Coefficients.B) * correction M E x)
    (onBarM N F x Coefficients.B * (correction M E x - correction N F x))
  rw [show (onBarM M E x Coefficients.B - onBarM N F x Coefficients.B) * correction M E x +
      onBarM N F x Coefficients.B * (correction M E x - correction N F x) =
      onBarM M E x Coefficients.B * correction M E x -
        onBarM N F x Coefficients.B * correction N F x by ring,
    normSq_mul,normSq_mul] at hk
  linarith only [h₁,h₂,h₃,hk]

private theorem extreme_difference (h : Shape M E x s ε)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) :
    normSq (Cbar M E x * W M E x 0 - Cbar N F x * W N F x 0) ≤
      2*ε^2*normSq (W M E x 0-W N F x 0) + 2*A*normSq (W N F x 0) := by
  have h₁ := mul_le_mul_of_nonneg_right h.outgoing (normSq_nonneg (W M E x 0-W N F x 0))
  have h₂ := mul_le_mul_of_nonneg_right (dCbar d) (normSq_nonneg (W N F x 0))
  have hh := norm_add (Cbar M E x * (W M E x 0-W N F x 0))
    ((Cbar M E x - Cbar N F x) * W N F x 0)
  rw [show Cbar M E x * (W M E x 0-W N F x 0) + (Cbar M E x - Cbar N F x) * W N F x 0 =
    Cbar M E x * W M E x 0 - Cbar N F x * W N F x 0 by ring,normSq_mul,normSq_mul] at hh
  linarith only [h₁,h₂,hh]

theorem Two.normal_bound (p : Two M N E F x) (hn : E 0 x = axis 0)
    (hs : Band s) (h : Shape M E x s ε) (g : Shape N F x s ε)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s)
    (hb : normSq (onBarM N F x Coefficients.B) ≤ 8*weak s) (he : ε^2 ≤ 1) :
    normSq (D (axis 0) (correction M E-correction N F) x) ≤
      8*ε^2*normSq (W M E x 0-W N F x 0) + 8*A*normSq (W N F x 0) +
      2520*ε^2*A*envelope s := by
  have h₁ := extreme_difference h d
  have h₂ := triple_difference hs h g d hb he
  have h₃ := cubic_bound hs h g d he
  let a := Cbar M E x * W M E x 0 - Cbar N F x * W N F x 0
  let b := onBarM M E x Coefficients.B * correction M E x -
    onBarM N F x Coefficients.B * correction N F x
  let c := cubic M E x - cubic N F x
  have hid : D (axis 0) (correction M E-correction N F) x = -a + (-3*b) - c := by
    rw [show correction M E-correction N F =
      (fun z => correction M E z-correction N F z) by rfl,
      D_sub _ p.optical.correction_diff p.optical'.correction_diff,
      ← hn, correction_normal p.optical p.vacuum, p.normal, correction_normal p.optical' p.vacuum']
    dsimp only [a,b,c]
    ring
  rw [hid]
  refine (norm_three _ _ _).trans ?_
  rw [normSq_neg,norm_neg_three_mul]
  dsimp only [a,b,c]
  linarith only [h₁,h₂,h₃]

theorem Two.conormal_bound (p : Two M N E F x) (hn : E 0 x = axis 0)
    (hs : Band s) (hu : x 0^2 ≤ 4*power s)
    (h : Shape M E x s ε) (g : Shape N F x s ε)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A s)
    (hb : normSq (onBarM N F x Coefficients.B) ≤ 8*weak s) (he : ε^2 ≤ 1) :
    x 0^2 * normSq (D (axis 0) (correction M E-correction N F) x) ≤
      32*ε^2*density s (W M E x-W N F x) + 32*A*power s*normSq (W N F x 0) +
      10080*ε^2*A*envelope s := by
  have hu' := hu.trans (mul_le_mul_of_nonneg_left ((Band.pow_upper hs).trans hs.unit)
    (by norm_num : (0:ℝ) ≤ 4))
  have h₁ := mul_le_mul_of_nonneg_left (p.normal_bound hn hs h g d hb he) (sq_nonneg (x 0))
  have h₂ := mul_le_mul_of_nonneg_left (density0 s (W M E x-W N F x)) (sq_nonneg ε)
  rw [Pi.sub_apply] at h₂
  have ha := d.nonneg
  have h₃ := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (sq_nonneg ε) (normSq_nonneg (W M E x 0-W N F x 0)))
  have h₄ := mul_le_mul_of_nonneg_right hu (mul_nonneg ha (normSq_nonneg (W N F x 0)))
  have h₅ := mul_le_mul_of_nonneg_right hu'
    (mul_nonneg (mul_nonneg (sq_nonneg ε) ha) (envelope_nonneg s))
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Vacuum.Cap.Comparison
