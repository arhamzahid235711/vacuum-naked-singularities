module

public import Vacuum.Geometry.PointCodazzi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Raw and corrected lighter slots have an energy cost independent of
the extreme slot. The row multiplier is chosen before the solution
or bootstrap constants. After one normal derivative the combined
bound has singular weight w^(−2/3) only in the purely geometric term.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Shell Complex

variable {n k : ℕ} {f g : Signal n}

namespace Site

variable (s : Site n)

def light := lighter n (W s.M s.E) s.x
def lightRate := s.light + s.geom n * s.shapeRate
def forceRate := mag (-(1/3)) s.x * (1+s.geom n)
def rowRate := s.forceRate * s.lightRate

theorem light_nonneg : 0 ≤ s.light := by
  unfold light lighter
  exact Finset.sum_nonneg fun _ _ => sumSq_nonneg ..

theorem light_raw : s.light ≤ s.lightRate :=
  le_add_of_nonneg_right (mul_nonneg (s.geom_nonneg n) s.shape_nonneg)

theorem light_P : s.geom n * s.shapeRate ≤ s.lightRate :=
  le_add_of_nonneg_left s.light_nonneg

theorem mag_large : 1 ≤ mag (-(1/3)) s.x :=
  (mag_zero _).symm.le.trans (mag_anti s.annular (by norm_num))

theorem force_shape : s.shapeRate ≤ s.forceRate :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mag_nonneg ..)

theorem force_normal : 1 ≤ s.forceRate :=
  one_le_mul_of_one_le_of_one_le s.mag_large (le_add_of_nonneg_right (s.geom_nonneg _))

theorem low_row : s.lightRate ≤ s.rowRate :=
  le_mul_of_one_le_left (s.light_nonneg.trans s.light_raw) s.force_normal

theorem square_force : s.shapeRate*s.shapeRate ≤ s.rowRate := by
  have ht : mag (-(1/3)) s.x ≤ s.forceRate :=
    le_mul_of_one_le_right (mag_nonneg ..) (le_add_of_nonneg_right (s.geom_nonneg _))
  nth_rw 1 [shapeRate]
  rw [mul_assoc]
  exact mul_le_mul ht s.light_P (mul_nonneg (s.geom_nonneg _) s.shape_nonneg)
    (zero_le_one.trans s.force_normal)

theorem cubic_force : s.geom n * (s.shapeRate*s.shapeRate) ≤ s.rowRate := by
  rw [mul_left_comm]
  exact mul_le_mul s.force_shape s.light_P
    (mul_nonneg (s.geom_nonneg _) s.shape_nonneg) (zero_le_one.trans s.force_normal)

theorem weighted_row (hg : s.geom n ≤ 1) :
    mag (5/6) s.x * s.rowRate ≤ 2*(s.light + s.geom n ^ 2) := by
  have ha : mag (5/6) s.x * mag (-(1/3)) s.x ≤ 1 := by
    rw [← mag_add s.annular]
    exact (mag_anti s.annular (by norm_num)).trans_eq (mag_zero _)
  have hb : mag (5/6) s.x * mag (-(1/3)) s.x * mag (-(1/3)) s.x ≤ 1 := by
    rw [← mag_add s.annular,← mag_add s.annular]
    exact (mag_anti s.annular (by norm_num)).trans_eq (mag_zero _)
  have hh := add_le_add_right hg (1:ℝ)
  have hl := mul_le_mul ha hh (by exact add_nonneg zero_le_one (s.geom_nonneg n)) zero_le_one
  have hr := mul_le_mul hb hh (by exact add_nonneg zero_le_one (s.geom_nonneg n)) zero_le_one
  unfold rowRate lightRate forceRate shapeRate
  linarith only [mul_le_mul_of_nonneg_right hl s.light_nonneg,
    mul_le_mul_of_nonneg_right hr (sq_nonneg (s.geom n))]

end Site

theorem Control.as_force (h : Control k f Site.shapeRate) : Control k f Site.forceRate :=
  h.mono Site.force_shape

theorem Control.as_row (h : Control k f Site.lightRate) : Control k f Site.rowRate :=
  h.mono Site.low_row

theorem Control.row_times (h : Control k f Site.forceRate) (h' : Control k g Site.lightRate) :
    Control k (fun s x => f s x * g s x) Site.rowRate := h.multiply h'

theorem light_control (n : ℕ) (i : Fin 5) (hi : i ≠ 0) :
    Control n (fun s : Site n => s.curvature i) Site.lightRate := by
  refine ⟨fun s => (contDiffAt_pi.mp s.fields.W_reg i).of_le (Nat.cast_le.mpr (by omega)),
    fun s => s.light_nonneg.trans s.light_raw,?_⟩
  intro K hc hk
  refine ⟨1,zero_le_one,fun s _ => ?_⟩
  rw [one_mul]
  apply le_trans _ s.light_raw
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  exact Finset.single_le_sum (f:=fun j : Slot => sumSq n (s.curvature j.succ) s.x)
    (fun _ _ => sumSq_nonneg ..) (Finset.mem_univ j)

theorem light_correction (n : ℕ) :
    Control n (fun s : Site n => correction s.M s.E) Site.lightRate := by
  have hc := CoeffBound.regular_part (entry_geometry n .Cbar (by norm_num [Entry.exponent]))
  have hb := CoeffBound.shape_part (shear_control n)
  exact (hc.multiply hb).mono Site.light_P

end Vacuum.Geometry.Spin.Spherical.Calc
