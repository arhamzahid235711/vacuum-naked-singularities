module

public import Vacuum.Geometry.RayTrace
public import Vacuum.Geometry.WeightedNormal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Controlling vertical derivatives of the incoming shapes in a
conormal drift. The extreme component costs only (7), since the
vertical derivative is multiplied by u before commutation. No
pointwise curvature estimate and no N derivative of W₀ are used.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Complex
open scoped ComplexConjugate

variable {n : ℕ} {f : Signal n} {a : ℝ}

theorem Quadratic.weaker (h : Quadratic f a) :
    Control n f (fun s => mag a s.x * s.geom n) :=
  (show TwoLevels f _ _ from h).high.mono fun s => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (s.geom_nonneg _) s.geom_small) (mag_nonneg ..)

theorem CoeffBound.weaker (h : CoeffBound f a) {b : ℝ} (hb : b ≤ a) :
    Control n f (fun s => mag b s.x * s.geom n) :=
  (show TwoLevels f _ _ from h).high.mono fun s => mul_le_mul_of_nonneg_right
    (mag_anti s.annular hb) (s.geom_nonneg _)

theorem weighted_shape (h : Control n f (fun s => mag a s.x * s.geom n)) (ha : 0 ≤ 2+a) :
    Control n (fun s x => U x * f s x) (fun s => s.geom n) := by
  apply ((U_control n n).multiply h).mono
  intro s
  rw [← mul_assoc,← mag_add s.annular]
  exact mul_le_of_le_one_left (s.geom_nonneg _) ((mag_anti s.annular ha).trans (mag_zero _).le)

theorem trace_vertical (n : ℕ) :
    Control n (fun s : Site n => du 0 (s.connection .Bbar)) (fun s => s.geom n) := by
  have hb := entry_geometry n .Bbar (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hm := entry_geometry n .Bm (a:=-(1/3)) (by norm_num [Entry.exponent])
  have h₀ := (hb.weaker (by norm_num : -(1/3:ℝ) + -(1/3) ≤ -(1/3))).smooth rho_coeff
  have h₁ := (hb.quadratic hb).weaker
  have h₂ := (hm.quadratic hm.cnj).weaker
  apply (weighted_shape (((h₀.factor 2).sub h₁).sub h₂) (by norm_num)).congr
  intro s
  filter_upwards [s.fields.trace_source] with y hy
  rw [← normal_u]
  exact congrArg (U y * ·) hy.symm

theorem shear_vertical (n : ℕ) :
    Control n (fun s : Site n => du 0 (s.connection .Bm)) (fun s => s.curv n + s.geom n) := by
  have hb := entry_geometry n .Bbar (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hm := entry_geometry n .Bm (a:=-(1/3)) (by norm_num [Entry.exponent])
  have h₀ := (hm.weaker (by norm_num : -(1/3:ℝ) + -(1/3) ≤ -(1/3))).smooth rho_coeff
  have h₁ := (hb.quadratic hm).weaker
  have hv := weighted_shape ((h₀.factor 2).sub (h₁.factor 2)) (by norm_num)
  have hw := (U_control n n).multiply (slot_control n le_rfl 0)
  have hh : Control n (fun s x => U x * s.curvature 0 x)
      (fun s : Site n => s.curv n + s.geom n) := by
    apply hw.mono
    intro s
    rw [← mul_assoc,← mag_add s.annular]
    exact (mul_le_of_le_one_left (s.curv_nonneg _)
      ((mag_anti s.annular (by norm_num [curvatureExponent] : 0 ≤ 2 + curvatureExponent 0)).trans
        (mag_zero _).le)).trans (le_add_of_nonneg_right (s.geom_nonneg _))
  apply (hh.neg.add (hv.mono fun s => le_add_of_nonneg_left (s.curv_nonneg _))).congr
  intro s
  filter_upwards [s.fields.incoming_source] with y hy
  change -(U y * W s.M s.E y 0) +
    U y * (2 * (rho y * Bm s.M s.E y) - 2 * (connectionField s.M s.E .Bbar y * Bm s.M s.E y))
    = du 0 (Bm s.M s.E) y
  rw [← normal_u,hy]
  ring

end Vacuum.Geometry.Spin.Spherical.Calc
