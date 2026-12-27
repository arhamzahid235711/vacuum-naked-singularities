module

public import Vacuum.Cap.DriftGap

/-! Lower-order Codazzi terms. The only background of size one in
the products with the boost multiplies the already improved boost gap.
Spin errors always multiply a shear. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {ε : ℝ}

theorem SmallFields.spin (h : SmallFields M E n x ε) :
    normSq (screenSpin M E x - polarSpin x) ≤ 4*bound x ε := by
  rw [spin_error]
  apply (norm_sub _ _).trans
  rw [normSq_conj]
  linarith only [h.value .Am,h.value .Abar]

theorem SmallFields.boost (h : SmallFields M E n x ε) :
    normSq (boostPair M E x) ≤ bound x ε := by
  rw [boost_entry h.chart.optical,normSq_neg]
  exact h.value .BL

namespace Face.Sample

variable {P : Face} {a : Slot}
variable (h : P.Sample n x ε)
include h

omit h in
theorem perturbative (P : Face) (x : Vec) (ε : ℝ) :
    (P.difference x * loss x) * bound x ε ≤ P.rawControl x ε := by
  have hg := mul_nonneg (sq_nonneg ε) (P.gradients_nonneg x)
  unfold rawControl envelopeCost weighted bound
  linarith only [P.curvature_nonneg x,hg,P.first_nonneg x]

theorem spin_difference :
    normSq ((screenSpin P.M P.E x - polarSpin x) - (screenSpin P.N P.F x - polarSpin x))
      ≤ 4 * (P.difference x * loss x) := by
  rw [spin_error,spin_error,sub_sub_sub_comm,← map_sub (starRingEnd ℂ)]
  apply (norm_sub _ _).trans
  rw [normSq_conj]
  have hh := h.conn .Am
  have hg := h.conn .Abar
  simp only [entry,Pi.sub_apply] at hh hg
  linarith only [hh,hg]

theorem boost_difference :
    normSq (boostPair P.M P.E x - boostPair P.N P.F x) ≤ P.difference x * loss x := by
  rw [boost_entry h.left.chart.optical,boost_entry h.right.chart.optical,neg_sub_neg,
    ← neg_sub (connectionField P.M P.E .BL x),normSq_neg]
  exact h.conn .BL

theorem spin_term (ha : Normal a) :
    normSq ((screenSpin P.M P.E x-polarSpin x)*shapeShear P.M P.E a x -
      (screenSpin P.N P.F x-polarSpin x)*shapeShear P.N P.F a x) ≤
      16*P.rawControl x ε := by
  apply (product_delta _ _ _ _).trans
  have ht := mul_le_mul h.spin_difference (h.left.shear ha).2 (normSq_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg (P.difference_nonneg _) (loss_pos _)))
  have hv := mul_le_mul h.right.spin (h.shear ha) (normSq_nonneg _)
    (mul_nonneg (by norm_num) (bound_nonneg _ _))
  simp only [system,physical,System.difference,Pi.sub_apply] at hv
  linarith only [ht,hv,perturbative P x ε]

theorem boost_shear (ha : Normal a) :
    normSq (conj (boostPair P.M P.E x)*shapeShear P.M P.E a x -
      conj (boostPair P.N P.F x)*shapeShear P.N P.F a x) ≤
      4*P.rawControl x ε := by
  apply (product_delta _ _ _ _).trans
  rw [← map_sub (starRingEnd ℂ),normSq_conj,normSq_conj]
  have ht := mul_le_mul h.boost_difference (h.left.shear ha).2 (normSq_nonneg _)
    (mul_nonneg (P.difference_nonneg _) (loss_pos _))
  have hv := mul_le_mul h.right.boost (h.shear ha) (normSq_nonneg _) (bound_nonneg _ _)
  simp only [system,physical,System.difference,Pi.sub_apply] at hv
  linarith only [ht,hv,perturbative P x ε]

theorem boost_trace (ha : Normal a) :
    normSq (boostPair P.M P.E x*shapeScalar P.M P.E a x -
      boostPair P.N P.F x*shapeScalar P.N P.F a x) ≤
      22*P.rawControl x ε := by
  apply (product_delta _ _ _ _).trans
  have hm := (P.first_components x (i:=2) (.inl rfl)).2.trans h.base_cost.2.2.2
  have ht := mul_le_mul_of_nonneg_left (h.left.scalar ha).value (normSq_nonneg (P.boost x))
  have hg := mul_le_mul_of_nonneg_right h.boost_difference (bound_nonneg x ε)
  have hv := mul_le_mul h.right.boost (h.scalar ha) (normSq_nonneg _) (bound_nonneg _ _)
  simp only [boost,system,physical,System.difference,Pi.sub_apply] at ht hm hv
  linarith only [ht,hv,hg,hm,perturbative P x ε]

end Face.Sample
end Vacuum.Cap.Comparison
