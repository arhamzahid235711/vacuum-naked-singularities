module

public import Vacuum.Cap.CodazziError

/-! The uncommuted angular forcing estimate on each physical cut.
It requires no mixed extreme of solution two. In the drift term the
conormal derivative of solution two is taken from its geometry sum. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face.Sample

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

private theorem three_errors (a b c d e f g : ℂ) (hg : normSq g = 1) :
    normSq (g*(a-b)-c-(g*(d-e)-f)) ≤
      4*(normSq (a-d)+normSq (b-e)+normSq (c-f)) := by
  rw [show g*(a-b)-c-(g*(d-e)-f)=g*((a-d)-(b-e))-(c-f) by ring]
  apply (norm_sub _ _).trans
  rw [normSq_mul,hg]
  linarith only [norm_sub (a-d) (b-e),normSq_nonneg (c-f)]

private theorem frame_difference (a b c d e f : ℂ) :
    normSq (a-b-2*c-(d-e-2*f)) ≤
      4*(normSq (a-d)+normSq (b-e)+4*normSq (c-f)) := by
  have ht := three_errors a b (2*c) d e (2*f) 1 (by simp)
  rw [one_mul,one_mul,← mul_sub,norm_two_mul] at ht
  exact ht

variable {P : Face} {n : ℕ} {x : Vec} {ε : ℝ} {a : Slot}
variable (h : P.Sample n x ε)
include h

theorem lower (ha : Normal a) :
    normSq (codazziLower P.M P.E a x-codazziLower P.N P.F a x) ≤
      108*P.rawControl x ε := by
  unfold codazziLower
  have hg : normSq (↑(orientation a)) = 1 := by
    rcases ha with rfl|rfl <;> simp [orientation]
  apply (three_errors _ _ _ _ _ _ _ hg).trans
  have ht : P.curvature x ≤ P.rawControl x ε :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε)
      (add_nonneg (P.weighted_nonneg x) (P.gradients_nonneg x))))
      (le_add_of_nonneg_right (P.first_nonneg _))
  linarith only [h.boost_trace ha,h.boost_shear ha,P.codazzi h.region ha,ht]

theorem screen (ha : Normal a) :
    normSq (Round.frameError P.M P.E a x-Round.frameError P.N P.F a x) ≤
      417000*P.rawControl x ε := by
  unfold Round.frameError
  rw [mul_assoc,mul_assoc]
  apply (frame_difference _ _ _ _ _ _).trans
  linarith only [((h.trace_contrast ha).md h).1,((h.shear_contrast ha).md h).2,
    h.spin_term ha,P.raw_nonneg x ε]

theorem forcing (ha : Normal a) :
    square (P.source a) x ≤ 14000000*P.rawControl x ε := by
  unfold square source
  rw [Pi.sub_apply,rawSource,rawSource,← mul_sub,add_sub_add_comm,normSq_mul,normSq_ofReal,← sq]
  apply (mul_le_mul (radius_bounds h.region).2.2 (norm_add _ _) (normSq_nonneg _)
    (by norm_num)).trans
  linarith only [h.lower ha,h.screen ha,P.raw_nonneg x ε]

end Vacuum.Cap.Comparison.Face.Sample
