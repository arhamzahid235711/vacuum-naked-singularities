module

public import Vacuum.Cap.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative pointwise inequality on a rescaled annulus. All
differences in the source are the actual physical differences. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {U : Polar} {A B s ε K : ℝ}

theorem axis_weight (hs : Band (x 0 / x 1)) (hv : 0 < x 1) (hh : x 1 ≤ 2) :
    x 0^2 ≤ 4*power (x 0/x 1) := by
  have h : x 1^2 ≤ 4 := by nlinarith
  rw [show x 0^2 = (x 0/x 1)^2 * x 1^2 by field_simp]
  rw [mul_comm]
  exact mul_le_mul h (Band.sq_lower hs) (sq_nonneg _) (by norm_num)

private theorem charge_bound (hε : ε^2 ≤ 1) (hc : 0 < x 1) (hh : x 1 ≤ 2)
    (R : ℝ) (hr : 0 ≤ R)
    (hd : ε^2*density s (W M E x-W N F x) ≤ R)
    (hp : singular s*normSq (correction M E x - correction N F x) ≤ 4*R)
    (hm : x 1^2*normSq (mD E x (correction M E-correction N F)) ≤ 162496*K^2*R)
    (ht : normSq (cubic M E x-cubic N F x) ≤ 36*R) :
    x 1^2 * charge s (amplitude ε (x 1)) (W M E x-W N F x)
      (correction M E x-correction N F x)
      (mD E x (correction M E-correction N F)) (cubic M E x-cubic N F x) ≤
      (32576 + 1299968*K^2)*R := by
  have h₁ := mul_le_mul_of_nonneg_left hp (sq_nonneg ε)
  have h₂ := mul_le_mul_of_nonneg_right hε hr
  have h₃ := mul_le_mul (show x 1^2 ≤ 4 by nlinarith) ht (normSq_nonneg _) (by norm_num)
  have h₄ : x 1^2 * amplitude ε (x 1) = ε^2 := by unfold amplitude; field_simp
  unfold charge buffer
  simp only [mul_add]
  rw [← mul_assoc (x 1 ^ 2) (6400 * _), ← mul_assoc (x 1 ^ 2) (6400 * _),
    mul_left_comm (x 1^2) 6400,h₄]
  linarith only [hd,h₁,h₂,h₃,hm]

private theorem nonneg_buffer (s : ℝ) (Y : Pack) (P : ℂ) : 0 ≤ buffer s Y P :=
  (density_nonnegative _ _).trans (buffer_ge _ _ _)

/-- Pointwise form of the annular comparison in UE-004. The constant
depends on the fixed angular bound, not the ratio to the front. -/
theorem Two.scaled (p : Two M N E F x) (hn : E 0 x = axis 0)
    (hc : ChartAt M E (coord 0) (coord 1) x)
    (gc : ChartAt N F (coord 0) (coord 1) x) (hv : 1 ≤ x 1) (hh : x 1 ≤ 2)
    (hr : (x 1-x 0)*U.ρ=1)
    (he : Small M E (coord 0) (coord 1) x U ε)
    (ge : Small N F (coord 0) (coord 1) x U ε)
    (hε : ε ≤ 1/16384) (hk : ε ≤ K) (ha : AngularBound E x K)
    (ht : Tangent M E x (x 0/x 1) ε) (gt : Tangent N F x (x 0/x 1) ε)
    (hl : Light (W N F) x (x 0/x 1) ε)
    (d : GapSize (gap (deviations M E x U) (deviations N F x U)) A (x 0/x 1))
    (df : FrameGap (E-F) x B) (C : Cutoff) :
    M.divergence (current M N E F (coord 0) (coord 1) C) x +
      (C.μ / 256)*density (x 0/x 1) (W M E x-W N F x) ≤
      10^11 * (1+K^2) * price M N E F x (x 0/x 1) ε A B := by
  let t := x 0/x 1
  let R := price M N E F x t ε A B
  have hs : Band t := hc.band
  have hu := axis_weight (x := x) hs hc.positive hh
  have hε' : ε^2 ≤ 1 := pow_le_one₀ he.nonneg (by linarith only [hε])
  have h := shape hc hv hr he hε
  have g := shape gc hv hr ge hε
  have hb := full_incoming gc hv hr ge hε'
  obtain ⟨hR,h₁,h₂,h₃,h₄,h₅,h₆⟩ := price_bounds M N E F x t ε B d.nonneg
  have hp : singular t*normSq (correction M E x-correction N F x) ≤ 4*R :=
    (weighted_correction hs h g d).trans (by dsimp only [R]; linarith only [h₃])
  have hcub : normSq (cubic M E x-cubic N F x) ≤ 36*R :=
    (cubic_bound hs h g d hε').trans (by dsimp only [R]; linarith only [h₃])
  have hm : x 1^2*normSq (mD E x (correction M E-correction N F)) ≤ 162496*K^2*R := by
    refine (p.projected hn hc he.toSmallGeometry hε' hs hu hk ha h g ht gt hb d).trans ?_
    rw [show (162496:ℝ)*K^2*R = 16*K^2*(10156*R) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [R]
    linarith only [h₁,h₂,h₃,h₄]
  have hq := charge_bound hε' hc.positive hh R hR h₁ hp hm hcub
  have hwb : x 1^2 * (A*buffer t (W N F x) (correction N F x)) ≤ 4*(5*R) := by
    have haux := mul_le_mul_of_nonneg_left (light_buffer hs hl g hε') d.nonneg
    exact mul_le_mul (show x 1^2 ≤ 4 by nlinarith) (haux.trans h₅)
      (mul_nonneg d.nonneg (nonneg_buffer _ _ _)) (by norm_num)
  have hw : x 1^2 * advection t (E-F) (W N F) x ≤ 256*R := by
    refine (advection_estimate df (time_gap hc gc) hs _).trans ?_
    have haux := mul_le_mul_of_nonneg_left (hl.principal hs) (sq_nonneg B)
    dsimp only [R]
    linarith only [h₆,haux]
  refine (p.energy hc hr he hε (d.row hs) C).trans ?_
  have hR' : 0 ≤ K^2*R := mul_nonneg (sq_nonneg _) hR
  simp only [R,t,ratio,coord_apply] at *
  linarith only [hp,hq,hwb,hw,hR,hR']

end Vacuum.Cap.Comparison
