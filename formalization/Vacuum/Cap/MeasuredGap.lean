module

public import Vacuum.Cap.LowInputs

/-! Squared difference fields in the given physical shell coordinates.
The cost on the right of the signed current is entirely determined
by the two metrics and their frames. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc

def connectionGap (M N : Lorentz) (E F : Tetrad) (x : Vec) :=
  ∑ i : Entry, normSq (scaledField M E i x - scaledField N F i x)

def frameGapSum (E F : Tetrad) (x : Vec) :=
  ∑ p : Slot × Slot, (velocity E p.1 p.2 x - velocity F p.1 p.2 x)^2

def frameGap (E F : Tetrad) (x : Vec) := 2 * Real.sqrt (frameGapSum E F x)

theorem connectionGap_nonneg (M N : Lorentz) (E F : Tetrad) (x : Vec) :
    0 ≤ connectionGap M N E F x := Finset.sum_nonneg fun _ _ => normSq_nonneg _

theorem frameGapSum_nonneg (E F : Tetrad) (x : Vec) :
    0 ≤ frameGapSum E F x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frameGap_sq (E F : Tetrad) (x : Vec) :
    frameGap E F x ^ 2 = 4*frameGapSum E F x := by
  rw [frameGap,mul_pow,Real.sq_sqrt (frameGapSum_nonneg E F x)]
  norm_num

theorem gap_entry (M N : Lorentz) (E F : Tetrad) (x : Vec) (i : Entry) :
    connectionField M E i x - connectionField N F i x =
      Entry.extract (gap (deviations M E x (polar x)) (deviations N F x (polar x))) i := by
  cases i <;> rfl

theorem gap_entry_bound (M N : Lorentz) (E F : Tetrad) {x : Vec} (hx : Annular x)
    (i : Entry) :
    normSq (Entry.extract (gap (deviations M E x (polar x)) (deviations N F x (polar x))) i)
      ≤ connectionGap M N E F x * mag (-(i.exponent+i.exponent)) x := by
  have h₀ : normSq (scaledField M E i x - scaledField N F i x) ≤ connectionGap M N E F x :=
    Finset.single_le_sum (f := fun j : Entry => normSq (scaledField M E j x - scaledField N F j x))
      (fun _ _ => normSq_nonneg _) (Finset.mem_univ i)
  rw [scaledField,scaledField,← mul_sub,gap_entry,normSq_mul,Calc.radial,normSq_ofReal,
    ← mag_add hx] at h₀
  have h := mul_le_mul_of_nonneg_right h₀ (mag_nonneg (-(i.exponent+i.exponent)) x)
  rw [mul_comm (mag _ x),mul_assoc,← mag_add hx,add_neg_cancel,mag_zero,mul_one] at h
  exact h

theorem measured_gap (M N : Lorentz) (E F : Tetrad) {x : Vec} (hx : Annular x) :
    GapSize (gap (deviations M E x (polar x)) (deviations N F x (polar x)))
      (connectionGap M N E F x) (x 0/x 1) := by
  have hh := gap_entry_bound M N E F hx
  constructor
  · simpa [Entry.extract,Entry.exponent,mag_zero] using hh .AL
  · simpa [Entry.extract,Entry.exponent,mag_zero] using hh .BL
  · have he := hh .CL
    rw [show -(Entry.CL.exponent+Entry.CL.exponent) = (3/2 : ℝ) by norm_num [Entry.exponent]] at he
    exact he
  · simpa [Entry.extract,Entry.exponent,mag_zero] using hh .Am
  · have he := hh .Bm
    rw [show -(Entry.Bm.exponent+Entry.Bm.exponent) = -(1/3 : ℝ) by norm_num [Entry.exponent]] at he
    exact he
  · simpa [Entry.extract,Entry.exponent,mag_zero] using hh .Cm
  · simpa [Entry.extract,Entry.exponent,mag_zero] using hh .Abar
  · have he := hh .Bbar
    rw [show -(Entry.Bbar.exponent+Entry.Bbar.exponent) = -(1/3 : ℝ)
        by norm_num [Entry.exponent]] at he
    exact he
  · simpa [Entry.extract,Entry.exponent,mag_zero] using hh .Cbar

theorem velocity_gap (E F : Tetrad) (x : Vec) (i j : Slot) :
    |velocity E i j x - velocity F i j x| ≤ Real.sqrt (frameGapSum E F x) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (frameGapSum_nonneg E F x)]
  exact Finset.single_le_sum
    (f := fun p : Slot × Slot => (velocity E p.1 p.2 x - velocity F p.1 p.2 x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (i,j))

theorem measured_frame (E F : Tetrad) {x : Vec} (hx : Annular x) :
    FrameGap (E-F) x (frameGap E F x) := by
  constructor
  · intro i _
    have hh := velocity_gap E F x i 0
    simp only [velocity,ite_true,Pi.sub_apply,← sub_div,sub_sub_sub_cancel_right,abs_div] at hh
    have h := (div_le_iff₀ (abs_pos.mpr hx.off)).mp hh
    rw [abs_mul,abs_of_pos hx.inside.2,frameGap,mul_assoc]
    exact mul_le_mul hx.scale.2 h (abs_nonneg _) (by norm_num)
  · intro i _ j hj
    have hh := velocity_gap E F x i j
    have h0 : j ≠ 0 := by rcases hj with rfl|rfl <;> decide
    simp only [velocity,ite_eq_right h0,Pi.sub_apply,sub_sub_sub_cancel_right] at hh
    rw [abs_mul,abs_of_pos hx.inside.2]
    exact mul_le_mul hx.scale.2 hh (abs_nonneg _) (by norm_num)

end Vacuum.Cap.Comparison
