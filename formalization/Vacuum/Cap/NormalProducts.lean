module

public import Vacuum.Cap.FaceQuantities

/-! Differential recovery of the incoming derivative in the two angular
forcing terms. A single loss |s|^(-2/3) in the square suffices. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

theorem product_delta (a b c d : ℂ) :
    normSq (a*b-c*d) ≤ 2*normSq (a-c)*normSq b + 2*normSq c*normSq (b-d) := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  simpa only [normSq_mul,mul_assoc] using norm_add ((a-c)*b) (c*(b-d))

namespace Face

variable {P : Face} {x : Vec} {n : ℕ} {ε : ℝ} {a : Slot} {p q r s : ℂ}

structure Paired (P : Face) (x : Vec) (p q : ℂ) : Prop where
  left : normSq p ≤ 10 * loss x
  right : normSq q ≤ 10 * loss x
  delta : normSq (p-q) ≤ P.difference x * loss x

theorem Paired.conjugate (h : P.Paired x p q) : P.Paired x (conj p) (conj q) := by
  constructor <;> simp only [← map_sub,normSq_conj,h.left,h.right,h.delta]

theorem Paired.product (h : P.Paired x p q) (g : P.Paired x r s) :
    normSq (p*r-q*s) ≤ 40*P.weighted x := by
  have h₁ := mul_le_mul h.delta g.left (normSq_nonneg r)
    (mul_nonneg (P.difference_nonneg x) (loss_pos x))
  have h₂ := mul_le_mul h.right g.delta (normSq_nonneg (r-s))
    (mul_nonneg (by norm_num) (loss_pos x))
  unfold weighted
  linarith only [h₁,h₂,product_delta p r q s]

namespace Sample

variable (h : P.Sample n x ε)
include h

theorem shape_pair (ha : Normal a) :
    P.Paired x (shapeShear P.M P.E a x) (shapeShear P.N P.F a x) := by
  have hm := (h.left.shear ha).2.trans h.clock
  have hn := (h.right.shear ha).2.trans h.clock
  exact ⟨by linarith only [hm,loss_pos x],by linarith only [hn,loss_pos x],h.shear ha⟩

theorem trace_pair (ha : Normal a) :
    P.Paired x (shapeScalar P.M P.E a x) (shapeScalar P.N P.F a x) := by
  have ha' : 8 + 2 * bound x ε ≤ 10 * loss x := by linarith only [h.clock,loss_large h.region]
  exact ⟨(h.left.scalar ha).value.trans ha',(h.right.scalar ha).value.trans ha',h.scalar ha⟩

end Sample
theorem vertical_multiply (h : Annular x) {a b c : ℂ}
    (ha : x 0 ^ 2 * normSq a ≤ 4 * P.curvature x)
    (hb : normSq b ≤ 40*P.weighted x) (hc : normSq c ≤ 40*P.weighted x) :
    x 0 ^ 2 * normSq (a-b-c) ≤ 1280 * (P.curvature x + P.weighted x) := by
  have ht : normSq (a-b-c) ≤ 4*(normSq a + normSq b + normSq c) := by
    linarith only [norm_sub (a-b) c,norm_sub a b,normSq_nonneg c]
  have hm := mul_le_mul (radius_bounds h).2.1 hb
    (normSq_nonneg b) (by norm_num)
  have hn := mul_le_mul (radius_bounds h).2.1 hc (normSq_nonneg c) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (x 0)),hm,hn,ha,P.curvature_nonneg x]

theorem vertical_identity (P : Face) (x : Vec) (h : P.E 0 x = axis 0) (g : P.F 0 x = axis 0)
    (f l : Scalar) :
    normSq (du 0 f x - du 0 l x) =
      x 0 ^ 2 * normSq (D (P.E 0 x) f x - D (P.F 0 x) l x) := by
  simp [h,g,du,conormal,D,real_smul,← mul_sub,normSq_mul,normSq_ofReal,sq]

theorem Sample.vertical_shear (h : P.Sample n x ε) (ha : Normal a) :
    normSq (du 0 (shapeShear P.M P.E a) x - du 0 (shapeShear P.N P.F a) x) ≤
      1280 * (P.curvature x + P.weighted x) := by
  rw [vertical_identity P x h.left.chart.incoming h.right.chart.incoming]
  have hb := (h.trace_pair (a:=0) (.inl rfl)).product (h.shape_pair ha)
  rcases ha with rfl|rfl
  · rw [shearN_eq,shearN_eq,Round.N_shear h.left.chart.optical h.left.chart.vacuum,
      Round.N_shear h.right.chart.optical h.right.chart.vacuum]
    have hw : x 0 ^ 2 * normSq (-P.wave 0 x) ≤ 4 * P.curvature x := by
      rw [normSq_neg]
      exact P.wave_extreme h.region
    apply le_trans _ (vertical_multiply h.region hw hb hb)
    simp only [wave,shearN_eq]
    exact le_of_eq (congrArg (fun z => x 0 ^ 2 * normSq z) (by ring))
  · rw [N_outgoing_shear h.left.chart.optical h.left.chart.vacuum,
      N_outgoing_shear h.right.chart.optical h.right.chart.vacuum]
    have hw : x 0 ^ 2 * normSq 0 ≤ 4*P.curvature x := by
      simp only [map_zero,mul_zero]
      exact mul_nonneg (by norm_num) (P.curvature_nonneg _)
    have hc := (h.shape_pair (a:=0) (.inl rfl)).product (h.trace_pair (a:=1) (.inr rfl))
    apply le_trans _ (vertical_multiply h.region hw hb hc)
    rw [shearN_eq,shearN_eq]
    exact le_of_eq (congrArg (fun z => x 0 ^ 2 * normSq z) (by ring))

theorem Sample.vertical_trace (h : P.Sample n x ε) (ha : Normal a) :
    normSq (du 0 (shapeScalar P.M P.E a) x - du 0 (shapeScalar P.N P.F a) x) ≤
      1280 * (P.curvature x + P.weighted x) := by
  rw [vertical_identity P x h.left.chart.incoming h.right.chart.incoming]
  have hb := (h.trace_pair (a:=0) (.inl rfl)).product (h.trace_pair ha)
  have hn := h.shape_pair (a:=0) (.inl rfl)
  rcases ha with rfl|rfl
  · rw [N_incoming h.left.chart.optical h.left.chart.vacuum,
      N_incoming h.right.chart.optical h.right.chart.vacuum]
    have hw : x 0 ^ 2 * normSq 0 ≤ 4*P.curvature x := by
      simp only [map_zero,mul_zero]
      exact mul_nonneg (by norm_num) (P.curvature_nonneg _)
    apply le_trans _ (vertical_multiply h.region hw hb (hn.product hn.conjugate))
    rw [shearN_eq,shearN_eq]
    exact le_of_eq (congrArg (fun z => x 0 ^ 2 * normSq z) (by ring))
  · rw [N_outgoing h.left.chart.optical h.left.chart.vacuum,
      N_outgoing h.right.chart.optical h.right.chart.vacuum]
    have hw : x 0 ^ 2 * normSq (conj (P.wave 2 x)) ≤ 4*P.curvature x := by
      rw [normSq_conj]
      exact mul_le_mul (radius_bounds h.region).2.1 (P.wave_late h.region (by decide))
        (normSq_nonneg _) (by norm_num)
    have hc := hn.conjugate.product (h.shape_pair (a:=1) (.inr rfl))
    apply le_trans _ (vertical_multiply h.region hw hb hc)
    rw [shearN_eq,shearN_eq,wave,map_sub (starRingEnd ℂ)]
    exact le_of_eq (congrArg (fun z => x 0 ^ 2 * normSq z) (by ring))

end Face
end Vacuum.Cap.Comparison
