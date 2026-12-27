module

public import Vacuum.Cap.AnnularRate
public import Vacuum.Geometry.LowCurvature
public import Vacuum.Geometry.InsertedBounds

/-! Recover the pointwise comparison inputs from the actual first-order
shell sums of the separate metrics. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {ε : ℝ} {n : ℕ}

theorem shell_shapes (h : GeometrySmall n M E x ε) :
    Small M E (coord 0) (coord 1) x (polar x) (2*ε) := by
  refine ⟨h.close,?_,?_,?_,?_,?_⟩
  · have hh := h.scaled .BL
    simp only [Entry.exponent,neg_zero,mag_zero,mul_one] at hh
    exact hh
  · have hh := h.scaled .CL
    simp only [Entry.exponent,neg_neg] at hh
    exact hh
  · have hh := h.scaled .Am
    simp only [Entry.exponent,neg_zero,mag_zero,mul_one] at hh
    exact hh
  · exact h.scaled .Bm
  · have hh := h.scaled .Cbar
    simp only [Entry.exponent,neg_zero,mag_zero,mul_one] at hh
    exact hh

theorem conormal_sum (hn : 1 ≤ n) (f : Scalar) (x : Vec) :
    conormalSquare f x ≤ 3*sumSq n f x := by
  have hh (i : Slot) := sumSq_ge (I := [i]) (n := n) hn f x
  have h₁ := hh 0
  have h₂ := hh 2
  have h₃ := hh 3
  simp [iter,du,conormal,D,real_smul,normSq_ofReal] at h₁ h₂ h₃
  unfold conormalSquare D
  linarith only [h₁,h₂,h₃]

theorem extreme_sum (hn : 1 ≤ n) (Z : Vec → Pack) (x : Vec) :
    Comparison.extreme Z x (x 0/x 1) ≤ 4*Calc.extreme n Z x := by
  unfold Comparison.extreme Calc.extreme
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Band.pow_nonneg _)
  have h₀ := sumSq_ge (I := []) (n := n) (by simp) (fun y => Z y 0) x
  simp only [iter] at h₀
  linarith only [h₀,conormal_sum hn (fun y => Z y 0) x]

private theorem light_sum {Z : Vec → Pack} (hx : Annular x)
    (h : weightedLow n Z x ≤ ε^2) (j : Fin 5) (hj : j ≠ 0) :
    sumSq n (fun y => Z y j) x ≤ ε^2*weak (x 0/x 1) := by
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  have he : sumSq n (fun y => Z y i.succ) x ≤ lighter n Z x :=
    Finset.single_le_sum (f := fun i : Slot => sumSq n (fun y => Z y i.succ) x)
      (fun _ _ => sumSq_nonneg ..) (Finset.mem_univ i)
  have hw := mul_le_mul_of_nonneg_right h (mag_nonneg (-(1/3)) x)
  rw [weightedLow, mul_comm (mag (1/3) x), mul_assoc, ← mag_add hx, add_neg_cancel,
    mag_zero, mul_one] at hw
  exact he.trans hw

theorem light_inputs {Z : Vec → Pack} (hx : Annular x) (hn : 1 ≤ n)
    (h : weightedLow n Z x ≤ ε^2) : Light Z x (x 0/x 1) (2*ε) := by
  have hh := light_sum hx h
  have hn' := mul_nonneg (sq_nonneg ε) (weak_nonneg (x 0/x 1))
  constructor
  · intro i hi
    refine (sumSq_ge (I := []) (n := n) (by simp) (fun y => Z y i) x).trans ?_
    linarith only [hh i hi,hn']
  · intro i hi
    linarith only [hh i hi,hn',conormal_sum hn (fun y => Z y i) x]

private theorem angular_entry (hc : ClassicalAt M E n x) (hn : 1 ≤ n)
    (h : GeometrySmall n M E x ε)
    (e : Entry) (i : Slot) (hi : Horizontal i) :
    normSq (D (axis i) (connectionField M E e) x) ≤
      ε^2 * mag (-(e.exponent+e.exponent)) x := by
  have hd := (hc.entry_reg e).differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hn)
  have hr := (radial_reg (n:=1) e.exponent hc.inside hc.off).differentiableAt one_ne_zero
  have hz : du i (radial e.exponent) x = 0 := by
    rw [radial_step _ _ hc.inside hc.off]
    rcases hi with rfl|rfl <;> simp [radialFactor]
  have hi' : conormal i x = axis i := by
    rcases hi with rfl|rfl <;> simp [conormal]
  have hu := (sumSq_ge (I := [i]) (n := n) hn (scaledField M E e) x).trans
    ((geometrySum_ge _ _ _ _ _).trans h.bound)
  unfold du at hz
  unfold scaledField at hu
  rw [iter,iter,du,D_product hr hd,hz,zero_mul,zero_add,hi',normSq_mul,
    Calc.radial,normSq_ofReal,← mag_add hc.annulus] at hu
  have h' := mul_le_mul_of_nonneg_right hu (mag_nonneg (-(e.exponent+e.exponent)) x)
  rw [mul_comm (mag _ x),mul_assoc,← mag_add hc.annulus,add_neg_cancel,mag_zero,mul_one] at h'
  exact h'

theorem tangent_inputs (hc : ClassicalAt M E n x) (hn : 1 ≤ n)
    (h : GeometrySmall n M E x ε) : Tangent M E x (x 0/x 1) (2*ε) := by
  have he (i : Slot) (hi : Horizontal i) :
      normSq (D (axis i) (Bm M E) x) ≤ ε^2 * weak (x 0/x 1) := by
    have hp := angular_entry hc hn h .Bm i hi
    rw [show -(Entry.Bm.exponent + Entry.Bm.exponent) = -(1/3 : ℝ) by
      norm_num [Entry.exponent]] at hp
    exact hp
  have hf (i : Slot) (hi : Horizontal i) :
      normSq (D (axis i) (Cbar M E) x) ≤ ε^2 := by
    have hp := angular_entry hc hn h .Cbar i hi
    simp only [Entry.exponent,add_zero,neg_zero,mag_zero,mul_one] at hp
    exact hp
  constructor
  · unfold angular
    linarith only [he 2 (Or.inl rfl),he 3 (Or.inr rfl),
      mul_nonneg (sq_nonneg ε) (weak_nonneg (x 0/x 1))]
  · unfold angular
    linarith only [hf 2 (Or.inl rfl),hf 3 (Or.inr rfl),sq_nonneg ε]

end Vacuum.Cap.Comparison
