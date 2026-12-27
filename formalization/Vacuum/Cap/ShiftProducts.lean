module

public import Vacuum.Cap.InitialLaws

/-! Screen velocities and the spin part of the connection have a
nonzero flat value. After subtraction the time component of each
screen vector carries an additional factor u. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

def componentWeight (j : Slot) (x : Vec) := if j=0 then x 0 ^ 2 else 1

theorem component_nonneg (j : Slot) (x : Vec) : 0 ≤ componentWeight j x := by
  unfold componentWeight
  split <;> positivity

theorem coord_weight (E : Tetrad) {x : Vec} (hx : Annular x) (i j : Slot) :
    (E i x j-field i x j)^2 = componentWeight j x * velocity E i j x ^ 2 := by
  by_cases hj : j=0
  · subst j
    simp [componentWeight,velocity,← mul_pow,mul_div_cancel₀ _ hx.off]
  · simp [componentWeight,velocity,hj]

theorem component_value {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {ε : ℝ}
    (h : SmallFields M E n x ε) (j : Slot) :
    normSq (coordPart E j x) ≤ (2*componentWeight j x)*bound x ε := by
  have hh (i : Slot) : (E i x j-field i x j)^2 ≤ componentWeight j x*bound x ε := by
    rw [coord_weight E h.chart.annulus]
    apply mul_le_mul_of_nonneg_left _ (component_nonneg ..)
    have hv := pow_le_pow_left₀ (abs_nonneg _) (h.small.drift i j) 2
    rw [sq_abs] at hv
    exact hv.trans (le_mul_of_one_le_right (sq_nonneg _) (loss_large h.chart.annulus))
  simp [normSq_apply,coordPart,screenCoord]
  linarith only [hh 2,hh 3]

namespace Face

variable {P : Face} {x : Vec} {n : ℕ} {ε : ℝ} {g f p q : Scalar} {d : ℝ}

def coordinate (P : Face) (j : Slot) := screenCoord P.E j - screenCoord P.F j

theorem coordinate_identity (P : Face) (hx : Annular x) (j : Slot) :
    normSq (P.coordinate j x) =
      componentWeight j x * (P.drift 2 j x ^ 2 + P.drift 3 j x ^ 2) := by
  have hh (i : Slot) : (P.E i x j-P.F i x j)^2 = componentWeight j x * P.drift i j x ^ 2 := by
    by_cases hj : j=0
    · subst j
      simp [componentWeight,drift,velocity,← sub_div,← mul_pow,mul_div_cancel₀ _ hx.off]
    · simp [componentWeight,drift,velocity,hj]
  simp [coordinate,screenCoord,normSq_apply,mul_add]
  linarith only [hh 2,hh 3]

structure Multiple (P : Face) (ε : ℝ) (x : Vec) (d : ℝ) (p q : Scalar) : Prop where
  nonneg : 0 ≤ d
  left : normSq (p x) ≤ d*bound x ε
  right : normSq (q x) ≤ d*bound x ε
  gap : normSq (p x-q x) ≤ d * (P.difference x * loss x)

theorem Multiple.conjugate (h : P.Multiple ε x d p q) :
    P.Multiple ε x d (fun y => conj (p y)) (fun y => conj (q y)) := by
  refine ⟨h.nonneg,?_,?_,?_⟩ <;>
    simp only [← map_sub (starRingEnd ℂ),normSq_conj,h.left,h.right,h.gap]

theorem Linear.by_multiple (h : P.Linear ε x f g) (k : P.Multiple ε x d p q)
    (hx : Annular x) : normSq (change f g p q x) ≤ 4*d * P.exposure ε x := by
  have ht := mul_le_mul h.gap k.left (normSq_nonneg _)
    (mul_nonneg (P.difference_nonneg _) (loss_pos _))
  have hu := mul_le_mul h.right k.gap (normSq_nonneg _) (bound_nonneg ..)
  have hv := mul_le_mul_of_nonneg_left (P.term_square ε hx) k.nonneg
  unfold change
  apply (product_delta _ _ _ _).trans
  linarith only [ht,hu,hv]

theorem Sample.coord_multiple (h : P.Sample n x ε) (j : Slot) :
    P.Multiple ε x (2*componentWeight j x) (coordPart P.E j) (coordPart P.F j) := by
  have hh : normSq (coordPart P.E j x-coordPart P.F j x) = normSq (P.coordinate j x) := by
    simp [coordPart,coordinate,sub_sub_sub_cancel_right]
  refine ⟨mul_nonneg (by norm_num) (component_nonneg ..),component_value h.left j,
    component_value h.right j,?_⟩
  rw [hh,P.coordinate_identity h.region]
  have hv : P.drift 2 j x ^ 2 + P.drift 3 j x ^ 2 ≤ 2*(P.difference x*loss x) := by
    linarith only [P.drift_le x 2 j,P.drift_le x 3 j,h.gain]
  exact (mul_le_mul_of_nonneg_left hv (component_nonneg ..)).trans_eq (by ring)

theorem Sample.spin_multiple (h : P.Sample n x ε) :
    P.Multiple ε x 4 (spinPart P.M P.E) (spinPart P.N P.F) :=
  ⟨by norm_num,h.left.spin,h.right.spin,h.spin_difference⟩

end Face
end Vacuum.Cap.Comparison
