module

public import Vacuum.Geometry.MixedEnvelope
public import Vacuum.Geometry.LowGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The mixed low curvature and geometry inputs in (8)–(9) control the
nonlinear products pointwise by a weighted curvature term and one
mixed term whose integral was estimated using Fubini.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

def extreme (n : ℕ) (Y : Vec → Pack) (x : Vec) :=
  power (x 0/x 1) * sumSq n (fun y => Y y 0) x

def lighter (n : ℕ) (Y : Vec → Pack) (x : Vec) :=
  ∑ i : Slot, sumSq n (fun y => Y y i.succ) x

def weightedLow (n : ℕ) (Y : Vec → Pack) (x : Vec) := mag (1/3) x * lighter n Y x

variable {x : Vec} {n : ℕ} {Y : Vec → Pack} {ε : ℝ}

theorem low_bound (hx : Annular x) :
    curvatureSum n Y x ≤ extreme n Y x + singular (x 0/x 1) * lighter n Y x := by
  rw [← curvature_total,Inputs.total,Fin.sum_univ_succ,extreme,lighter,Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sumSq_nonneg ..)
  change curvatureWeight (x 0/x 1) i.succ.val ≤ _
  simp only [curvatureWeight,Fin.val_succ,Nat.succ_ne_zero,↓reduceIte]
  split
  · exact hx.band.strong
  · exact le_rfl

theorem low_curvature (hx : Annular x) (hl : weightedLow n Y x ≤ ε^2) :
    curvatureSum n Y x ≤ extreme n Y x + 2 * ε^2 * kernel (x 0) := by
  apply (low_bound hx).trans
  apply add_le_add le_rfl
  have he : mag (-(5/6)) x * mag (1/3) x = singular (x 0/x 1) := by
    rw [← mag_add hx,show -(5/6:ℝ)+1/3 = -(1/2) by norm_num]
    rfl
  rw [← he,mul_assoc,mul_right_comm (2:ℝ)]
  exact mul_le_mul hx.kernel_le hl
    (mul_nonneg (mag_nonneg ..) (Finset.sum_nonneg (fun _ _ => sumSq_nonneg ..)))
    (mul_nonneg (by norm_num) (kernel_nonneg _))

structure LowAt (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec)
    (G : Vec → ℝ) (F : ℝ → ℝ → ℝ) (ε : ℝ) : Prop where
  point : ClassicalAt M E n x
  geom : geometrySum (low n) M E x ≤ ε^2
  high : geometrySum n M E x ≤ G x
  top : extreme (low n) (W M E) x ≤ F (x 1) (x 0)
  lower : weightedLow (low n) (W M E) x ≤ ε^2

variable {M : Lorentz} {E : Tetrad} {G : Vec → ℝ} {F : ℝ → ℝ → ℝ}

theorem LowAt.products (h : LowAt n M E x G F ε) :
    productInput n M E x ≤ ε^2 * curvatureSum n (W M E) x + mixedField G (enlarged F ε) x := by
  have hx := h.point.annulus
  have hh := (geometrySum_nonneg n M E x).trans h.high
  have h₁ := mul_le_mul_of_nonneg_right h.geom (curvatureSum_nonneg n (W M E) hx)
  have h₂ := mul_le_mul h.high
    ((low_curvature hx h.lower).trans (add_le_add h.top le_rfl))
    (curvatureSum_nonneg _ _ hx) hh
  have h₃ := mul_le_mul hx.kernel_le
    (mul_le_mul h.high h.geom (geometrySum_nonneg ..) hh)
    (mul_nonneg (geometrySum_nonneg ..) (geometrySum_nonneg ..))
    (mul_nonneg (by norm_num) (kernel_nonneg _))
  unfold productInput mixedField enlarged
  linarith only [h₁,h₂,h₃]

def majorant (n : ℕ) (B ε : ℝ) (M : Lorentz) (E : Tetrad)
    (G : Vec → ℝ) (F : ℝ → ℝ → ℝ) (x : Vec) :=
  (1+B^2) * (ε^2 * curvatureSum n (W M E) x + mixedField G (enlarged F ε) x) +
    B^2 * derivativeInput n M E x

theorem LowAt.shell (h : LowAt n M E x G F ε) (B : ℝ) :
    shellInput n B M E x ≤ majorant n B ε M E G F x :=
  add_le_add (mul_le_mul_of_nonneg_left h.products (by positivity)) le_rfl

end Vacuum.Geometry.Spin.Spherical.Calc
