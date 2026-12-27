module

public import Vacuum.Fixed.ScalarInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factoring the square of the transported height

For W = F² the three coefficients are its derivative with
respect to squared height, W/t² and (1−W)/(1−t²). The continuous
extensions and the Sobolev bounds follow from the same small
motion of W. Both denominators can vanish in the physical domain.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change
open Meridian

structure UnitFactor (m : ℕ) (p : ℝ → ℝ) : Prop where
  mem : InOrder m p
  inv : InOrder m (fun t => (p t)⁻¹)
  bounds : ∀ t ∈ heights, 1/2 ≤ p t ∧ p t ≤ 3/2

structure Factors {k : ℕ} (m : ℕ) (a : Axis k) (d e c : ℝ → ℝ) : Prop where
  slope : UnitFactor m d
  equator : UnitFactor m e
  pole : UnitFactor m c
  derivative : ∀ t ∈ strip, a.F t*deriv a.F t = t*d t
  square : ∀ t ∈ heights, a.F t^2 = t^2*e t
  radius : ∀ t ∈ heights, R (a.F t) = R t*c t

variable {m k : ℕ} {a : Axis k} {r : ℝ} {q : ℝ → ℝ}

theorem Tiny.unitFactor (ht : Tiny m r) (hm : 4 ≤ m) (h : Estimate m q (4*r)) :
    UnitFactor m (fun t => 1+q t) := by
  refine ⟨(InOrder.const _ 1).add ⟨_,h⟩,InOrder.inv hm ht h,?_⟩
  intro t hw
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((h.uniform (by omega) t hw).trans ht.point)
  constructor <;> linarith

theorem Axis.zero (a : Axis k) : a.F 0 = 0 := by
  have hu := a.odd 0 (by norm_num)
  rw [neg_zero] at hu
  linarith

theorem Axis.factors (a : Axis (m+2)) (hm : 4 ≤ m) (ht : Tiny m a.d)
    (h₁ : a.F 1 = 1) : ∃ d e c, Factors m a d e c := by
  obtain ⟨d,hd,hd'⟩ := weak_D hm a.square
  obtain ⟨e,he,he'⟩ := weak_equator hm a.square
  obtain ⟨c,hc,hc'⟩ := weak_pole hm a.square
  refine ⟨_,_,_,ht.unitFactor hm hd,ht.unitFactor hm he,ht.unitFactor hm hc,?_,?_,?_⟩
  · intro t hw
    have hu := hd' t hw
    rw [(((a.regular t hw).hasDerivAt.fun_pow 2).fun_sub
      ((hasDerivAt_id' t).fun_pow 2)).deriv] at hu
    norm_num at hu
    linarith
  · intro t hw
    have hu := he' t hw
    rw [a.zero] at hu
    linarith
  intro t hw
  have hu := hc' t hw
  rw [h₁] at hu
  unfold R at *
  linarith

end Vacuum.Fixed.Zonal.Change
