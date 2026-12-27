module

public import Vacuum.Geometry.TraceFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Low-order bookkeeping for every quantity of (U1). A single row
coefficient, including the incoming shear, may multiply any
quantity on the right. The geometric and curvature weights are
combined only after this multiplication.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex

variable {n k : ℕ} {f g : Signal n}

namespace Site
variable (s : Site n)

def traceRate := s.shapeRate + s.lightRate
def normalRate := s.forceRate * s.traceRate

theorem shape_trace : s.shapeRate ≤ s.traceRate :=
  le_add_of_nonneg_right (s.light_nonneg.trans s.light_raw)

theorem light_trace : s.lightRate ≤ s.traceRate := le_add_of_nonneg_left s.shape_nonneg

theorem trace_nonneg : 0 ≤ s.traceRate := s.shape_nonneg.trans s.shape_trace

theorem trace_normal : s.traceRate ≤ s.normalRate :=
  le_mul_of_one_le_left s.trace_nonneg s.force_normal

theorem row_normal : s.rowRate ≤ s.normalRate :=
  mul_le_mul_of_nonneg_left s.light_trace (zero_le_one.trans s.force_normal)

theorem weighted_trace (hg : s.geom n ≤ 1) :
    mag (1/3) s.x * s.traceRate ≤ 2*s.geom n + weightedLow n (W s.M s.E) s.x := by
  have hn := mul_le_of_le_one_left s.shape_nonneg hg
  have hh : s.traceRate ≤ 2*s.shapeRate + s.light := by
    unfold traceRate lightRate
    linarith only [hn]
  apply (mul_le_mul_of_nonneg_left hh (mag_nonneg (1/3) s.x)).trans_eq
  rw [mul_add,mul_left_comm,shapeRate,← mul_assoc (mag (1/3) _),← mag_add s.annular,
    add_neg_cancel,mag_zero,one_mul]
  rfl

theorem weighted_normal (hg : s.geom n ≤ 1) :
    mag (2/3) s.x * s.normalRate ≤ 2*(2*s.geom n + weightedLow n (W s.M s.E) s.x) := by
  have he : mag (2/3) s.x * s.normalRate =
      (1+s.geom n)*(mag (1/3) s.x * s.traceRate) := by
    rw [normalRate,forceRate,← mul_assoc,← mul_assoc,← mag_add s.annular,
      show (2/3:ℝ)+ -(1/3)=1/3 by norm_num]
    ring
  rw [he]
  exact mul_le_mul (by linarith) (s.weighted_trace hg)
    (mul_nonneg (mag_nonneg ..) s.trace_nonneg) (by norm_num)

end Site

theorem Control.of_shape (h : Control k f Site.shapeRate) : Control k f Site.traceRate :=
  h.mono Site.shape_trace

theorem Control.of_light (h : Control k f Site.lightRate) : Control k f Site.traceRate :=
  h.mono Site.light_trace

theorem Control.of_regular (h : Control k f (fun s => s.geom n)) : Control k f Site.traceRate :=
  h.shape.of_shape

theorem Control.to_normal (h : Control k f Site.traceRate) : Control k f Site.normalRate :=
  h.mono Site.trace_normal

theorem Control.normal_pair (h : Control k f Site.shapeRate) (h' : Control k g Site.shapeRate) :
    Control k (fun s x => f s x * g s x) Site.normalRate :=
  h.as_force.multiply h'.of_shape

theorem regular_entry (n : ℕ) (i : Entry) (hi : i.exponent ≤ 0) :
    Control n (fun s : Site n => s.connection i) (fun s => s.geom n) := by
  apply (TwoLevels.high (entry_geometry n i rfl)).mono
  intro s
  exact mul_le_of_le_one_left (s.geom_nonneg n)
    ((mag_anti s.annular (by linarith)).trans_eq (mag_zero _))

end Vacuum.Geometry.Spin.Spherical.Calc
