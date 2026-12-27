module

public import Vacuum.Cap.RayPrice

/-! Products of the measured connection deviations in normal transport.
The once differentiated bound has only one extra |u/v|^(-1/3) factor. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

structure Linear (P : Face) (ε : ℝ) (x : Vec) (f g : Scalar) : Prop where
  left : normSq (f x) ≤ bound x ε
  right : normSq (g x) ≤ bound x ε
  gap : normSq (f x-g x) ≤ P.difference x * loss x

structure Term (P : Face) (ε : ℝ) (x : Vec) (f g : Scalar) : Prop extends P.Linear ε x f g where
  df : DifferentiableAt ℝ f x
  dg : DifferentiableAt ℝ g x
  p : ∀ i, Horizontal i → normSq (D (axis i) f x) ≤ 4*bound x ε
  q : ∀ i, Horizontal i → normSq (D (axis i) g x) ≤ 4*bound x ε
  angle : ∀ i, Horizontal i → normSq (D (axis i) f x - D (axis i) g x) ≤ P.gradients x

variable {P : Face} {ε : ℝ} {x : Vec} {f g p q : Scalar} {n : ℕ}

theorem Linear.conj (h : P.Linear ε x f g) :
    P.Linear ε x (fun y => conj (f y)) (fun y => conj (g y)) := by
  constructor <;> simp only [← map_sub (starRingEnd ℂ),normSq_conj,h.left,h.right,h.gap]

theorem Term.conjugate (h : P.Term ε x f g) :
    P.Term ε x (fun y => conj (f y)) (fun y => conj (g y)) := by
  refine ⟨h.toLinear.conj,cnj_diff h.df,cnj_diff h.dg,?_,?_,?_⟩
  · intro i hi
    rw [D_cnj h.df,normSq_conj]
    exact h.p i hi
  · intro i hi
    rw [D_cnj h.dg,normSq_conj]
    exact h.q i hi
  · intro i hi
    rw [D_cnj h.df,D_cnj h.dg,← map_sub (starRingEnd ℂ),normSq_conj]
    exact h.angle i hi

def change (f g p q : Scalar) (y : Vec) := f y*p y-g y*q y

theorem Linear.product (h : P.Linear ε x f g) (k : P.Linear ε x p q) (hx : Annular x) :
    normSq (change f g p q x) ≤ 4 * P.exposure ε x := by
  have ha := mul_le_mul h.gap k.left (normSq_nonneg _) (mul_nonneg (P.difference_nonneg _)
    (loss_pos _))
  have hb := mul_le_mul h.right k.gap (normSq_nonneg _) (bound_nonneg ..)
  unfold change
  linarith only [ha,hb,product_delta (f x) (p x) (g x) (q x),P.term_square ε hx]

theorem Term.differential (h : P.Term ε x f g) (k : P.Term ε x p q)
    {i : Slot} (hi : Horizontal i) (hx : Annular x) :
    normSq (D (axis i) f x*p x-D (axis i) g x*q x) ≤ 10 * (loss x * P.exposure ε x) := by
  have ht := mul_le_mul (h.angle i hi) k.left (normSq_nonneg _) (P.gradients_nonneg _)
  have hu := mul_le_mul (h.q i hi) k.gap (normSq_nonneg _)
    (mul_nonneg (by norm_num) (bound_nonneg ..))
  have hv := mul_le_mul_of_nonneg_left (P.exposure_angle ε x) (loss_pos x)
  have hw : P.gradients x * bound x ε ≤ loss x * P.exposure ε x := by
    unfold bound
    linarith only [hv]
  apply (product_delta _ _ _ _).trans
  linarith only [ht,hu,hw,(P.term_square ε hx).trans (P.exposure_weak ε hx)]

theorem Term.change_diff (h : P.Term ε x f g) (k : P.Term ε x p q) :
    DifferentiableAt ℝ (change f g p q) x :=
  (h.df.mul k.df).sub (h.dg.mul k.dg)

theorem Term.derivative (h : P.Term ε x f g) (k : P.Term ε x p q)
    {i : Slot} (hi : Horizontal i) (hx : Annular x) :
    normSq (D (axis i) (change f g p q) x) ≤ 40 * (loss x * P.exposure ε x) := by
  have he : D (axis i) (change f g p q) x =
      D (axis i) f x*p x-D (axis i) g x*q x +
        (D (axis i) p x*f x-D (axis i) q x*g x) := by
    unfold change
    rw [D_sub _ (h.df.fun_mul k.df) (h.dg.fun_mul k.dg),D_product h.df k.df,
      D_product h.dg k.dg]
    ring
  rw [he]
  apply (norm_add _ _).trans
  linarith only [h.differential k hi hx,k.differential h hi hx]

theorem Sample.linear (h : P.Sample n x ε) (j : Entry) :
    P.Linear ε x (connectionField P.M P.E j) (connectionField P.N P.F j) :=
  ⟨h.left.value j,h.right.value j,h.conn j⟩

theorem Sample.linear_boost (h : P.Sample n x ε) :
    P.Linear ε x (boostPair P.M P.E) (boostPair P.N P.F) :=
  ⟨h.left.boost,h.right.boost,h.boost_difference⟩

theorem Sample.angle (h : P.Sample n x ε) {j : Entry}
    (hj : j = .Bbar ∨ j = .Bm ∨ j = .Cm ∨ j = .Cbar) :
    angular (P.entry j) x ≤ P.gradients x := by
  have ha := angular_nonneg P.incoming x
  have hb := angular_nonneg P.traceN x
  have hc := angular_nonneg P.outgoing x
  have hd := angular_nonneg P.traceL x
  have hh : angular (P.entry .Bbar) x = angular P.traceN x := by
    simpa only [base_angular] using angularSum_congr h.traceN_germ.symm 0
  unfold gradients
  rcases hj with rfl|rfl|rfl|rfl
  · rw [hh]
    linarith only [ha,hc,hd]
  · change angular P.incoming x ≤ _
    linarith only [hb,hc,hd]
  · rw [← traceL_entry]
    linarith only [ha,hb,hc]
  · change angular P.outgoing x ≤ _
    linarith only [ha,hb,hd]

theorem Sample.term (h : P.Sample n x ε) (j : Entry)
    (hj : j = .Bbar ∨ j = .Bm ∨ j = .Cm ∨ j = .Cbar) :
    P.Term ε x (connectionField P.M P.E j) (connectionField P.N P.F j) := by
  have he (i : Slot) (hi : Horizontal i) (f : Scalar) :
      D (axis i) f x = du i f x := by
    rcases hi with rfl|rfl <;> rfl
  refine ⟨h.linear j,h.left.diff j,h.right.diff j,?_,?_,?_⟩
  · intro i hi
    rw [he i hi]
    exact h.left.jet _ (.inr hi)
  · intro i hi
    rw [he i hi]
    exact h.right.jet _ (.inr hi)
  · intro i hi
    rw [he i hi,he i hi]
    exact (horizontal_gap hi (h.left.diff _) (h.right.diff _)).trans (h.angle hj)

end Vacuum.Cap.Comparison.Face
