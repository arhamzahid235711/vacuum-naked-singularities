module

public import Vacuum.Cap.DifferenceEnergy
public import Vacuum.Geometry.ProjectedCorrection
import Mathlib.Tactic.Linarith

/-! Principal differences in the actual shell coordinates. The normal
frame is common. The horizontal and L discrepancies do not contain a
time derivative and their normal components carry the necessary u. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex

/-- The three measured components of a frame difference, in scale
units. No derivative estimates are required for the difference. -/
structure FrameGap (H : Tetrad) (x : Vec) (B : ℝ) : Prop where
  normal : ∀ i, i ≠ 0 → |x 1 * H i x 0| ≤ B * |x 0|
  angular : ∀ i, i ≠ 0 → ∀ j, Horizontal j → |x 1 * H i x j| ≤ B

def principalNorm (s : ℝ) (Z : Vec → Pack) (x : Vec) :=
  let A (j : Fin 5) := conormalSquare (fun t => Z t j) x
  power s * A 0 + A 1 + A 2 + A 3 + A 4

variable {M N : Lorentz} {E F H : Tetrad} {x : Vec} {B s : ℝ}

theorem time_gap (h : ChartAt M E (coord 0) (coord 1) x)
    (g : ChartAt N F (coord 0) (coord 1) x) (i : Slot) : (E-F) i x 1 = 0 := by
  have he := (h.v_normal i).trans (g.v_normal i).symm
  simpa [D,sub_eq_zero] using he

private theorem directions (h : FrameGap H x B) (ht : ∀ i, H i x 1 = 0)
    (f : Vec → ℂ) (i : Slot) (hi : i ≠ 0) :
    x 1^2 * normSq (D (H i x) f x) ≤ 4*B^2*conormalSquare f x :=
  projected_norm f (ht i) (h.normal i hi)
    (h.angular i hi _ (Or.inl rfl)) (h.angular i hi _ (Or.inr rfl))

private theorem screen_directions (h : FrameGap H x B) (ht : ∀ i, H i x 1 = 0)
    (f : Vec → ℂ) :
    x 1^2 * normSq (mD H x f) ≤ 16*B^2*conormalSquare f x ∧
    x 1^2 * normSq (barMD H x f) ≤ 16*B^2*conormalSquare f x := by
  have he := directions h ht f 2 (by decide)
  have hg := directions h ht f 3 (by decide)
  unfold mD barMD
  constructor
  · refine (mul_le_mul_of_nonneg_left (norm_add _ _) (sq_nonneg _)).trans ?_
    rw [normSq_mul,normSq_I,one_mul]
    linarith only [he,hg]
  · refine (mul_le_mul_of_nonneg_left (norm_sub _ _) (sq_nonneg _)).trans ?_
    rw [normSq_mul,normSq_I,one_mul]
    linarith only [he,hg]

private theorem single_advection (h : FrameGap H x B) (ht : ∀ i, H i x 1 = 0)
    (Z : Vec → Pack) (i : Slot) :
    x 1^2 * (normSq (advL H Z x i) + normSq (advN H Z x i)) ≤
      32*B^2 * (conormalSquare (left Z i) x + conormalSquare (fun t => Z t i.succ) x) := by
  have he := directions h ht (left Z i) 1 (by decide)
  have hg := (screen_directions h ht (left Z i)).2
  have hj := (screen_directions h ht (fun t => Z t i.succ)).1
  rw [advL,advN,normSq_neg,mul_add]
  have hl := mul_le_mul_of_nonneg_left
    (norm_sub (D (H 1 x) (left Z i) x) (mD H x fun t => Z t i.succ)) (sq_nonneg (x 1))
  have ha := mul_nonneg (sq_nonneg B) (conormal_nonneg (left Z i) x)
  linarith only [he,hg,hj,hl,ha]

/-- Exact weights on the conormal derivatives. In particular only W₀
requires the mixed bound. -/
theorem advection_estimate (h : FrameGap H x B) (ht : ∀ i, H i x 1 = 0)
    (hs : Band s) (Z : Vec → Pack) :
    x 1^2 * advection s H Z x ≤ 64*B^2 * principalNorm s Z x := by
  let A (j : Fin 5) := conormalSquare (fun t => Z t j) x
  have he : x 1^2 * advection s H Z x ≤
      32*B^2 * (∑ i : Slot, rowWeight s i * (A i.castSucc + A i.succ)) := by
    unfold advection rowMass
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm,mul_left_comm (32*B^2)]
    exact mul_le_mul_of_nonneg_left (single_advection h ht Z i) (row_nonneg s i)
  have ha (j : Fin 5) : 0 ≤ A j := conormal_nonneg _ _
  have hw : power s * A 1 ≤ A 1 :=
    mul_le_of_le_one_left (ha 1) ((Band.pow_upper hs).trans hs.unit)
  refine he.trans ?_
  change 32*B^2 * _ ≤ 64*B^2 * (power s * A 0 + A 1 + A 2 + A 3 + A 4)
  rw [show 64*B^2 = (32*B^2)*2 by ring, mul_assoc (32*B^2) 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp [Fin.sum_univ_four,rowWeight]
  linarith only [hw,mul_nonneg (Band.pow_nonneg s) (ha 0),ha 4]

end Vacuum.Cap.Comparison
