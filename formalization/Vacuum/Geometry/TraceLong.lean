module

public import Vacuum.Geometry.TraceNormal
import Mathlib.Tactic.Ring

/-!
Complete the ordinary normal estimates on (U1), including the
longitudinal fields and the outgoing connection. Powers are not
placed on the values of any trace, even in the start estimate.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Filter
open scoped Topology ComplexConjugate

theorem outgoing_shear_normal (n : ℕ) :
    Control n (fun s : Site n => normal (shapeShear s.M s.E 1)) Site.normalRate := by
  have ha := (out_control n).shape
  have hb := CoeffBound.shape_part (shear_control n)
  have ht := CoeffBound.shape_part (trace_control n)
  have hs := (out_shear_control n).shape
  have hh := (ht.normal_pair hs).neg.sub (hb.normal_pair ha)
  have hv := hh.add (hs.of_shape.to_normal.smooth rho_coeff)
  apply (hv.sub (hb.of_shape.to_normal.smooth rho_coeff)).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,s.fields.fixed] with y hy he
  rw [normal,← he,N_outgoing_shear hy s.fields.vacuum,trace_entry hy]
  simp only [U1.outPart,Site.connection]
  ring

theorem transverse_normal (n : ℕ) :
    Control n (fun s : Site n => normal (Round.transverse s.M s.E)) Site.normalRate := by
  have ha := (out_control n).shape
  have hb := (CoeffBound.regular_part (boost_control n)).shape
  have hs := (out_shear_control n).shape
  have hw := (light_control n 3 (by decide)).of_light.to_normal
  have hh := (ha.normal_pair hb).add (hs.normal_pair hb.cnj)
  apply ((hw.cnj.add (hh.add (hb.of_shape.to_normal.smooth rho_coeff))).factor 2).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,s.fields.fixed] with y hy he
  rw [normal,← he,N_transverse hy s.fields.vacuum]
  simp only [U1.outPart,Site.curvature]
  ring

theorem longitudinal_normal (n : ℕ) :
    Control n (fun s : Site n => normal (longitudinal s.M s.E)) Site.normalRate := by
  have hb := (CoeffBound.regular_part (boost_control n)).shape
  have hs := (CoeffBound.regular_part (spin_control n)).shape
  have hw := (light_control n 2 (by decide)).of_light.to_normal
  have hh := (hb.normal_pair hs).add (hb.of_shape.to_normal.smooth polarSpin_coeff)
  have hv := (hw.cnj.factor 2).add ((hb.normal_pair hb.cnj).factor 2)
  apply (hv.add (hh.sub hh.cnj)).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,s.fields.fixed] with y hy he
  rw [normal,← he,N_longitudinal hy s.fields.vacuum]
  simp only [longProduct,imaginaryTwice,Site.curvature,map_add,map_mul,map_sub]
  ring

theorem shift_normal (n : ℕ) (j : Slot) :
    Control n (fun s : Site n => normal (U1.shiftPart s.E j)) Site.normalRate := by
  have hb := (CoeffBound.regular_part (boost_control n)).shape
  have hs := (CoeffBound.regular_part (coord_control n j)).shape
  have hl := (longitudinal_control n).of_regular.to_normal
  have hh := (hb.cnj.normal_pair hs).add (hb.cnj.of_shape.to_normal.smooth (polar_coord_coeff j))
  apply ((hh.add hh.cnj).sub ((hl.add hl.cnj).factor (1/2 * ↑(axis 0 j)))).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,eventually_eventually_nhds.mpr s.fields.fixed]
    with y hy he
  unfold U1.shiftPart
  rw [normal,D_sub _ (longitudinalCoord_diff hy j)
    (differentiableAt_const _),D_const,N_longitudinalCoord hy he]
  simp only [longVelocity,realTwice,coordPart,Pi.sub_apply,map_add,map_mul,map_sub]
  ring

end Vacuum.Geometry.Spin.Spherical.Calc
