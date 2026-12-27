module

public import Vacuum.Cap.PairDifference

/-! Difference equations for the four actual curvature pairs of two
vacua sharing the affine coordinate derivative. W₂ and W₂−P retain
their different roles. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex

def opL (E : Tetrad) (Y : Vec → Pack) (P : Vec → ℂ) (x : Vec) (i : Slot) :=
  principalL E (left Y i) (right Y P i) x

def opN (E : Tetrad) (Y : Vec → Pack) (P : Vec → ℂ) (x : Vec) (i : Slot) :=
  principalN E (left Y i) (right Y P i) x

def defectL (E : Tetrad) (U : Polar) (Y : Vec → Pack) (P : Vec → ℂ) (x : Vec) (i : Slot) :=
  opL E Y P x i - U.Lrow i (Y x i.castSucc) (secondSlot (Y x) (P x) i)

def defectN (E : Tetrad) (U : Polar) (Y : Vec → Pack) (P : Vec → ℂ) (x : Vec) (i : Slot) :=
  opN E Y P x i - U.Nrow i (Y x i.castSucc) (secondSlot (Y x) (P x) i)

variable {M N : Lorentz} {E F : Tetrad} {x : Vec}
    {Y Z : Vec → Pack} {P Q : Vec → ℂ}

private theorem defectL_gap (E F : Tetrad) (U : Polar)
    (hY : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hZ : ∀ i, DifferentiableAt ℝ (fun y => Z y i) x)
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) (i : Slot) :
    defectL E U (Y-Z) (P-Q) x i =
      defectL E U Y P x i - defectL F U Z Q x i -
        (if i=1 then mD (E-F) x Q else 0) - advL (E-F) Z x i := by
  unfold defectL opL
  rw [principalL_sub E hY hZ hP hQ]
  simp only [Pi.sub_apply, second_sub, Lrow_sub]
  rw [show principalL E (left Z i) (right Z Q i) x =
    principalL F (left Z i) (right Z Q i) x +
      (advL (E-F) Z x i + if i=1 then mD (E-F) x Q else 0) from
    sub_eq_iff_eq_add'.mp (principalL_gap E F hZ hQ i)]
  abel

private theorem defectN_gap (U : Polar) (h0 : E 0 x = F 0 x)
    (hY : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hZ : ∀ i, DifferentiableAt ℝ (fun y => Z y i) x)
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) (i : Slot) :
    defectN E U (Y-Z) (P-Q) x i =
      defectN E U Y P x i - defectN F U Z Q x i - advN (E-F) Z x i := by
  unfold defectN opN
  rw [principalN_sub E hY hZ hP hQ]
  simp only [Pi.sub_apply, second_sub, Nrow_sub]
  rw [show principalN E (left Z i) (right Z Q i) x =
    principalN F (left Z i) (right Z Q i) x + advN (E-F) Z x i from
    sub_eq_iff_eq_add'.mp (principalN_gap h0 Z Q i)]
  abel

/-- Pointwise assumptions for two regular vacuum charts. -/
structure Two (M N : Lorentz) (E F : Tetrad) (x : Vec) : Prop where
  optical : OpticalAt M E x
  optical' : OpticalAt N F x
  vacuum : M.IsVacuum
  vacuum' : N.IsVacuum
  regular : ContDiffAt ℝ 3 M.g x
  regular' : ContDiffAt ℝ 3 N.g x
  normal : E 0 x = F 0 x

namespace Two

variable (h : Two M N E F x)
include h

/-- The derivative of the second P in the angular frame discrepancy
cancels exactly. Only the first m acting on the difference remains. -/
theorem left_row (U : Polar) (i : Slot) :
    defectL E U (W M E-W N F) (correction M E-correction N F) x i =
      (deviations M E x U).L (W M E x-W N F x)
        (mD E x (correction M E-correction N F)) i +
      (gap (deviations M E x U) (deviations N F x U)).L (W N F x) 0 i -
      advL (E-F) (W N F) x i := by
  have hY := h.optical.W_diff h.regular
  have hZ := h.optical'.W_diff h.regular'
  rw [defectL_gap E F U hY hZ h.optical.correction_diff h.optical'.correction_diff,
    defectL, defectL, opL, opL, (h.optical.physical_pairs h.vacuum h.regular i).1,
    (h.optical'.physical_pairs h.vacuum' h.regular' i).1, L_deviation,L_deviation,gap_L,
    m_gap,m_sub E h.optical.correction_diff h.optical'.correction_diff]
  congr 3
  abel

/-- The second system has no W₀ in the corrected row and no
discrepancy of the normal directions. -/
theorem right_row (U : Polar) (i : Slot) :
    defectN E U (W M E-W N F) (correction M E-correction N F) x i =
      (deviations M E x U).N (W M E x-W N F x)
        (correction M E x-correction N F x) (cubic M E x-cubic N F x) i +
      (gap (deviations M E x U) (deviations N F x U)).N
        (W N F x) (correction N F x) 0 i - advN (E-F) (W N F) x i := by
  have hY := h.optical.W_diff h.regular
  have hZ := h.optical'.W_diff h.regular'
  rw [defectN_gap U h.normal hY hZ h.optical.correction_diff h.optical'.correction_diff,
    defectN, defectN, opN, opN, (h.optical.physical_pairs h.vacuum h.regular i).2,
    (h.optical'.physical_pairs h.vacuum' h.regular' i).2,
    N_deviation h.optical, N_deviation h.optical', gap_N]

end Two

end Vacuum.Cap.Comparison
