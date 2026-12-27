module

public import Vacuum.Cap.ScreenDerivatives

/-! The difference of the two horizontal derivatives in Codazzi.
The flat term in the differentiated scalar is retained against the
difference of the divided screen velocities. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round

variable {P : Face} {x : Vec} {n : ℕ} {ε : ℝ} {f g : Scalar} {i j : Slot}

def piece (P : Face) (i j : Slot) (f g : Scalar) (x : Vec) :=
  (velocity P.E i j x : ℂ) * du j f x - (velocity P.F i j x : ℂ) * du j g x

theorem Sample.piece_basic (h : P.Sample n x ε) (i j : Slot) (f g : Scalar) :
    normSq (P.piece i j f g x) ≤ 2*ε^2*normSq (du j f x-du j g x) +
      2*P.drift i j x ^ 2*normSq (du j g x) := by
  have hd : (velocity P.E i j x)^2 ≤ ε^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.left.small.drift i j) 2
  have he := product_delta (du j f x) (velocity P.E i j x) (du j g x) (velocity P.F i j x)
  rw [← ofReal_sub,normSq_ofReal,normSq_ofReal] at he
  unfold piece drift
  rw [mul_comm _ (du j f x),mul_comm _ (du j g x)]
  have ht := mul_le_mul_of_nonneg_right hd (normSq_nonneg (du j f x-du j g x))
  linarith only [he,ht]

theorem Contrast.temporal (d : P.Contrast x ε f g) (h : P.Sample n x ε)
    (hi : Horizontal i) : normSq (P.piece i 0 f g x) ≤ 3000*P.rawControl x ε := by
  obtain ⟨ha,hb,_,hd⟩ := h.base_cost
  have hv := mul_le_mul_of_nonneg_left d.vertical (sq_nonneg ε)
  have ht := mul_le_mul_of_nonneg_left d.second.vertical (sq_nonneg (P.drift i 0 x))
  have hs := mul_le_mul_of_nonneg_right (P.drift_le x i 0) (bound_nonneg x ε)
  have hf := (P.first_components x hi).1
  linarith only [ha,hb,hd,hv,ht,hs,hf,h.piece_basic i 0 f g,P.raw_nonneg x ε]

theorem Contrast.horizontal (d : P.Contrast x ε f g) (h : P.Sample n x ε)
    (i : Slot) (hj : Horizontal j) : normSq (P.piece i j f g x) ≤ 10*P.rawControl x ε := by
  obtain ⟨_,hb,hc,_⟩ := h.base_cost
  have hv := mul_le_mul_of_nonneg_left (d.angles j hj) (sq_nonneg ε)
  have ht := mul_le_mul_of_nonneg_left (d.second.angle j hj) (sq_nonneg (P.drift i j x))
  have hs := mul_le_mul_of_nonneg_right (P.drift_le x i j) (bound_nonneg x ε)
  linarith only [hb,hc,hv,ht,hs,h.piece_basic i j f g]

theorem Contrast.push (d : P.Contrast x ε f g) (h : P.Sample n x ε)
    (hi : Horizontal i) :
    normSq (pushed P.E i f x - pushed P.F i g x) ≤ 13000*P.rawControl x ε := by
  have he : pushed P.E i f x - pushed P.F i g x =
      P.piece i 0 f g x + P.piece i 2 f g x + P.piece i 3 f g x := by
    unfold pushed piece
    ring
  rw [he]
  have hu := norm_add (P.piece i 0 f g x + P.piece i 2 f g x) (P.piece i 3 f g x)
  have ht := norm_add (P.piece i 0 f g x) (P.piece i 2 f g x)
  linarith only [hu,ht,d.temporal h hi,d.horizontal h i (j:=2) (.inl rfl),
    d.horizontal h i (j:=3) (.inr rfl),P.raw_nonneg x ε]

theorem Contrast.md (d : P.Contrast x ε f g) (h : P.Sample n x ε) :
    normSq (mD (P.E-field) x f - mD (P.F-field) x g) ≤ 52000*P.rawControl x ε ∧
    normSq (barMD (P.E-field) x f - barMD (P.F-field) x g) ≤ 52000*P.rawControl x ε := by
  have hh (a b c d : ℂ) (ha : normSq (a-c) ≤ 13000*P.rawControl x ε)
      (hb : normSq (b-d) ≤ 13000*P.rawControl x ε) :
      normSq (a+I*b-(c+I*d)) ≤ 52000*P.rawControl x ε ∧
      normSq (a-I*b-(c-I*d)) ≤ 52000*P.rawControl x ε := by
    rw [show a+I*b-(c+I*d) = (a-c)+I*(b-d) by ring,
      show a-I*b-(c-I*d) = (a-c)-I*(b-d) by ring]
    constructor
    · apply (norm_add _ _).trans
      rw [normSq_mul,normSq_I]
      linarith only [ha,hb]
    · apply (norm_sub _ _).trans
      rw [normSq_mul,normSq_I]
      linarith only [ha,hb]
  rw [(pushed_md h.left.chart f).eq_of_nhds,(pushed_md h.right.chart g).eq_of_nhds,
    (pushed_bar h.left.chart f).eq_of_nhds,(pushed_bar h.right.chart g).eq_of_nhds]
  exact hh _ _ _ _ (d.push h (.inl rfl)) (d.push h (.inr rfl))

end Vacuum.Cap.Comparison.Face
