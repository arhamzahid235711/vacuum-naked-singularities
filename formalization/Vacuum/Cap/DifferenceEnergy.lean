module

public import Vacuum.Cap.DifferenceBianchi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise signed difference inequality before estimating the
discrepancy of the two frames. The quadratic form is the actual
first-metric current. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex

def rowMass (s : ℝ) (p q : Slot → ℂ) :=
  ∑ i, rowWeight s i * (normSq (p i) + normSq (q i))

def advection (s : ℝ) (H : Tetrad) (Z : Vec → Pack) (x : Vec) :=
  rowMass s (advL H Z x) (advN H Z x)

theorem row_nonneg (s : ℝ) (i : Slot) : 0 ≤ rowWeight s i := by
  unfold rowWeight
  split
  · exact Band.pow_nonneg _
  · exact zero_le_one

theorem rowMass_nonneg (s : ℝ) (p q : Slot → ℂ) : 0 ≤ rowMass s p q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (row_nonneg s i)
    (add_nonneg (normSq_nonneg _) (normSq_nonneg _))

theorem three_rows (s : ℝ) {p q : Slot → ℂ} (a b c d e f : Slot → ℂ)
    (hp : ∀ i, p i = a i + c i - e i) (hq : ∀ i, q i = b i + d i - f i) :
    rowMass s p q ≤ 4 * (rowMass s a b + rowMass s c d + rowMass s e f) := by
  unfold rowMass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hp,hq,← mul_add,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (row_nonneg s i)
  linarith only [norm_three (a i) (c i) (e i),norm_three (b i) (d i) (f i)]

theorem forcing_eq (s v : ℝ) (U : Polar) (Y : Vec → Pack) (P : Vec → ℂ)
    (E : Tetrad) (x : Vec) :
    forcing s v U (Y x) (P x) (opL E Y P x) (opN E Y P x) =
      v^2 * rowMass s (defectL E U Y P x) (defectN E U Y P x) := by
  simp only [forcing,rowMass,rowSquare,defectL,defectN,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def current (M N : Lorentz) (E F : Tetrad) (u v : Vec → ℝ) (C : Cutoff) :=
  weighted E (C.weights u v) (W M E-W N F) (correction M E-correction N F)

def charge (s A : ℝ) (Y : Pack) (P dP T : ℂ) :=
  6400*A*buffer s Y P + 8*normSq dP + 4*normSq T

namespace Two

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {U : Polar}
    {A B s : ℝ} (h : Two M N E F x)
include h

theorem row_estimate (hs : Band s) (hd : RowSize (deviations M E x U) A s)
    (hg : RowSize (gap (deviations M E x U) (deviations N F x U)) B s) :
    rowMass s (defectL E U (W M E-W N F) (correction M E-correction N F) x)
        (defectN E U (W M E-W N F) (correction M E-correction N F) x) ≤
      4 * (charge s A (W M E x-W N F x) (correction M E x-correction N F x)
        (mD E x (correction M E-correction N F)) (cubic M E x-cubic N F x)
        + 6400*B*buffer s (W N F x) (correction N F x)
        + advection s (E-F) (W N F) x) := by
  refine (three_rows s _ _ _ _ _ _ (h.left_row U) (h.right_row U)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · exact hd.ledger hs _ _ _ _
  · simpa [rowMass] using hg.ledger hs (W N F x) (correction N F x) 0 0

/-- Comparison inequality valid on the punctured chart, before
any matching at the front. -/
theorem energy {u v : Vec → ℝ} {ε : ℝ} (hc : ChartAt M E u v x)
    (hr : (v x-u x)*U.ρ=1) (he : Small M E u v x U ε) (hε : ε ≤ 1/16384)
    (hg : RowSize (gap (deviations M E x U) (deviations N F x U)) B (ratio u v x))
    (C : Cutoff) :
    let t := ratio u v x
    let Y := W M E x-W N F x
    let P := correction M E x-correction N F x
    M.divergence (current M N E F u v C) x + (C.μ/256)*density t Y ≤
      6144 * (singular t * normSq P +
        (v x)^2 * (4 * (charge t (amplitude ε (v x)) Y P
          (mD E x (correction M E-correction N F)) (cubic M E x-cubic N F x)
          + 6400*B*buffer t (W N F x) (correction N F x)
          + advection t (E-F) (W N F) x))) := by
  have hy (i : Fin 5) : DifferentiableAt ℝ
      (fun y => (W M E - W N F) y i) x :=
    (h.optical.W_diff h.regular i).fun_sub (h.optical'.W_diff h.regular' i)
  have hp := h.optical.correction_diff.sub h.optical'.correction_diff
  have ht := hc.damped_pairs (Y := W M E-W N F) hr (he.close hc h.optical) (by linarith only [hε]) C hy hp
    (opL E (W M E-W N F) _ x) (opN E (W M E-W N F) _ x) (fun _ => rfl) (fun _ => rfl)
  rw [forcing_eq] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  exact mul_le_mul_of_nonneg_left (h.row_estimate hc.band (he.row_size hc) hg) (sq_nonneg _)

end Two

end Vacuum.Cap.Comparison
