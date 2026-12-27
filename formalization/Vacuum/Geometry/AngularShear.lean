module

public import Vacuum.Geometry.AngularProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Only the two true shape shears, not the full connection, need one
additional coordinate angular derivative. The derivative of Bₘ is
paid in Sₙ without a singular weight; C_{m̄} uses Mₙ. In particular
the Sₙ factor is never multiplied by a low singular coefficient.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

variable {n : ℕ} {M : Lorentz} {E : Tetrad} {x : Vec} {K : Set Vec}

theorem ClassicalAt.shears (h : ClassicalAt M E n x) :
    ContDiffAt ℝ (↑(n+1 : ℕ)) (Bm M E) x ∧ ContDiffAt ℝ (↑(n+1 : ℕ)) (Cbar M E) x := by
  have hg := h.metric.of_le (Nat.cast_le.mpr (show n+2 ≤ n+3 by omega))
  have he := h.tetrad
  simp only [Nat.cast_succ] at hg he ⊢
  exact ⟨Bm_regular h.here.inside hg he,Cbar_regular h.here.inside hg he⟩

def angularSum (n : ℕ) (f : Scalar) (x : Vec) :=
  sumSq n (du 2 f) x + sumSq n (du 3 f) x

theorem angularSum_nonneg (n : ℕ) (f : Scalar) (x : Vec) : 0 ≤ angularSum n f x :=
  add_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)

theorem angularSum_ge {i : Slot} (hi : Horizontal i) (n : ℕ) (f : Scalar) (x : Vec) :
    sumSq n (du i f) x ≤ angularSum n f x := by
  rcases hi with rfl|rfl
  · exact le_add_of_nonneg_right (sumSq_nonneg ..)
  · exact le_add_of_nonneg_left (sumSq_nonneg ..)

def extraCost (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  (mag (-(1/3)) x * (2 * geometrySum n M E x + angularSum n (Cbar M E) x) +
    angularSum n (Bm M E) x) * geometrySum (low n) M E x

theorem extraCost_nonneg (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :
    0 ≤ extraCost n M E x :=
  mul_nonneg (add_nonneg (mul_nonneg (mag_nonneg ..)
    (add_nonneg (mul_nonneg (by norm_num) (geometrySum_nonneg ..)) (angularSum_nonneg ..)))
    (angularSum_nonneg ..)) (geometrySum_nonneg ..)

theorem demand_angular {i : Slot} (hi : Horizontal i) (n : ℕ) :
    Control n (fun s : Site n => du i (correction s.M s.E))
      (fun s => extraCost n s.M s.E s.x) := by
  have hc : CoeffBound (fun s : Site n => Cbar s.M s.E) 0 :=
    entry_geometry n .Cbar (by norm_num [Entry.exponent])
  have hb : CoeffBound (fun s : Site n => Bm s.M s.E) (-(1/3)) :=
    entry_geometry n .Bm (by norm_num [Entry.exponent])
  apply (Control.leibniz hc hb (fun s => s.fields.shears.2) (fun s => s.fields.shears.1) i).mono
  intro s
  have hh := mul_le_mul_of_nonneg_right
    (angularSum_ge hi n (Cbar s.M s.E) s.x)
    (mul_nonneg (mag_nonneg (-(1/3)) s.x) (s.geom_nonneg (low n)))
  have ht := mul_le_mul_of_nonneg_right
    (angularSum_ge hi n (Bm s.M s.E) s.x) (s.geom_nonneg (low n))
  simp only [Site.geom,mag_zero,one_mul,extraCost] at hh ht ⊢
  linarith only [hh,ht]

theorem derivative_estimate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Site n, s.x ∈ K →
      derivativeInput n s.M s.E s.x ≤
        C * (productInput n s.M s.E s.x + extraCost n s.M s.E s.x) := by
  obtain ⟨A,hA,ha⟩ := (demand_conormal n).estimate hc hk
  obtain ⟨B,hB,hb⟩ := (demand_angular (i:=2) (.inl rfl) n).estimate hc hk
  obtain ⟨C,hC,hh⟩ := (demand_angular (i:=3) (.inr rfl) n).estimate hc hk
  refine ⟨A+B+C,by positivity,fun s hs => ?_⟩
  have hm := add_nonneg hB hC
  unfold derivativeInput
  rw [show productInput n s.M s.E s.x = s.products from rfl]
  linarith only [ha s hs,hb s hs,hh s hs,mul_nonneg hm s.products_nonneg,
    mul_nonneg hA (extraCost_nonneg n s.M s.E s.x)]

end Vacuum.Geometry.Spin.Spherical.Calc
