module

public import Vacuum.Cap.DifferenceAdvection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pointwise sizes in the positive annulus. A is a squared
difference size. The weak shape and the L connection each retain
their distinct radial weights. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex

def weak (s : ℝ) := |s| ^ (-(1/3) : ℝ)

theorem weak_nonneg (s : ℝ) : 0 ≤ weak s := Real.rpow_nonneg (abs_nonneg _) _

theorem weak_le {s : ℝ} (h : Band s) : weak s ≤ singular s :=
  Real.rpow_le_rpow_of_exponent_ge h.pos h.unit (by norm_num)

theorem weak_envelope {s : ℝ} (h : Band s) : singular s * weak s = envelope s := by
  unfold singular weak envelope
  rw [← Real.rpow_add h.pos]
  norm_num

theorem weak_sq {s : ℝ} (h : Band s) : weak s ^ 2 ≤ envelope s := by
  rw [sq,← weak_envelope h]
  exact mul_le_mul_of_nonneg_right (weak_le h) (weak_nonneg _)

theorem weak_large {s : ℝ} (h : Band s) : 1 ≤ weak s := by
  rw [← Real.rpow_zero |s|]
  exact Real.rpow_le_rpow_of_exponent_ge h.pos h.unit (by norm_num)

theorem weak_env {s : ℝ} (h : Band s) : weak s ≤ envelope s := by
  rw [← weak_envelope h]
  exact le_mul_of_one_le_left (weak_nonneg _) h.strong

/-- A physical, dimensionless gap bound on the connection coefficients. -/
structure GapSize (g : Deviations) (A s : ℝ) : Prop where
  AL : normSq g.AL ≤ A
  BL : normSq g.BL ≤ A
  CL : normSq g.CL ≤ A * |s| ^ (3/2 : ℝ)
  Am : normSq g.Am ≤ A
  Bm : normSq g.Bm ≤ A * weak s
  Cm : normSq g.Cm ≤ A
  Abar : normSq g.Abar ≤ A
  Bbar : normSq g.Bbar ≤ A * weak s
  Cbar : normSq g.Cbar ≤ A

theorem GapSize.nonneg {g : Deviations} {A s : ℝ} (h : GapSize g A s) : 0 ≤ A :=
  (normSq_nonneg _).trans h.AL

theorem GapSize.row {g : Deviations} {A s : ℝ} (h : GapSize g A s) (hs : Band s) :
    RowSize g A s := by
  refine ⟨h.AL,h.BL,?_,h.Am,?_,h.Cm,h.Abar,?_,h.Cbar⟩
  · exact h.CL.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs.pos hs.unit (by norm_num)) h.nonneg)
  · exact h.Bm.trans (mul_le_mul_of_nonneg_left (weak_le hs) h.nonneg)
  · exact h.Bbar.trans (mul_le_mul_of_nonneg_left (weak_le hs) h.nonneg)

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {U : Polar} {A s ε : ℝ}

theorem amp_le (ε : ℝ) {v : ℝ} (hv : 1 ≤ v) : amplitude ε v ≤ ε^2 :=
  div_le_self (sq_nonneg ε) (one_le_pow₀ hv)

theorem dBm (h : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) :
    normSq (Bm M E x - Bm N F x) ≤ A * weak s := h.Bm

theorem dCm (h : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) :
    normSq (onM M E x Coefficients.C - onM N F x Coefficients.C) ≤ A := by
  simpa only [gap,deviations,sub_sub_sub_cancel_right] using h.Cm

theorem dCbar (h : GapSize (gap (deviations M E x U) (deviations N F x U)) A s) :
    normSq (Cbar M E x - Cbar N F x) ≤ A := h.Cbar

/-- The three scalar shape bounds used by the correction products.
The full Cm includes a nonzero flat part. -/
structure Shape (M : Lorentz) (E : Tetrad) (x : Vec) (s ε : ℝ) : Prop where
  incoming : normSq (Bm M E x) ≤ ε^2 * weak s
  outgoing : normSq (Cbar M E x) ≤ ε^2
  full : normSq (onM M E x Coefficients.C) ≤ 4

theorem shape (hc : ChartAt M E (coord 0) (coord 1) x) (hv : 1 ≤ x 1)
    (hr : (x 1-x 0)*U.ρ = 1)
    (h : Small M E (coord 0) (coord 1) x U ε) (he : ε ≤ 1/16384) :
    Shape M E x (x 0/x 1) ε := by
  refine ⟨(h.weak_shear hc).trans (mul_le_mul_of_nonneg_right
    (amp_le ε hv) (weak_nonneg _)), (scaled_square hc.positive h.Cbar).trans (amp_le ε hv), ?_⟩
  have hb : ‖onM M E x Coefficients.C‖ ≤ 2 :=
    (le_mul_of_one_le_left (norm_nonneg _) hv).trans (h.C_bound hc hr he)
  rw [normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by norm_num)

end Vacuum.Cap.Comparison
