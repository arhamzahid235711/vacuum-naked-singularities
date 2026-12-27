module

public import Vacuum.Geometry.TracePolar
import Mathlib.Tactic.Ring

/-!
Transport estimates through the null seam for the transverse frame,
incoming expansion and spin connection. Every source uses the lower
curvature slots, a smooth multiplier or two geometric factors.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Filter
open scoped Topology ComplexConjugate

theorem coord_normal (n : ℕ) (j : Slot) :
    Control n (fun s : Site n => normal (coordPart s.E j)) Site.normalRate := by
  have ha := (CoeffBound.regular_part (coord_control n j)).shape
  have hb := CoeffBound.shape_part (shear_control n)
  have ht := CoeffBound.shape_part (trace_control n)
  have hu := (CoeffBound.regular_part (boost_control n)).of_regular.to_normal
  have hh := ((hu.factor (-↑(axis 0 j))).sub (ht.normal_pair ha)).sub (hb.normal_pair ha.cnj)
  have hv := (hh.sub (ht.of_shape.to_normal.smooth (polar_coord_coeff j))).sub
    (hb.of_shape.to_normal.smooth (polar_coord_coeff j).cnj)
  apply (hv.add (ha.of_shape.to_normal.smooth rho_coeff)).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,patch_open.eventually_mem s.fields.inside,
    eventually_eventually_nhds.mpr s.fields.fixed] with y hy hx he
  exact (N_coordPart hy hx he j).symm

theorem spin_normal (n : ℕ) :
    Control n (fun s : Site n => normal (spinPart s.M s.E)) Site.normalRate := by
  have ha := (CoeffBound.regular_part (spin_control n)).shape
  have hb := CoeffBound.shape_part (shear_control n)
  have ht := CoeffBound.shape_part (trace_control n)
  have hw := (light_control n 1 (by decide)).of_light.to_normal
  have hh := (hw.cnj.sub (ht.normal_pair ha)).add (hb.cnj.normal_pair ha.cnj)
  have hv := (hh.sub (ht.of_shape.to_normal.smooth polarSpin_coeff)).add
    (hb.of_shape.to_normal.smooth polarSpin_coeff).cnj
  apply (hv.add (ha.of_shape.to_normal.smooth rho_coeff)).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,patch_open.eventually_mem s.fields.inside,
    s.fields.fixed] with y hy hx he
  exact (N_spinPart hy hx s.fields.vacuum he).symm

theorem boost_normal (n : ℕ) :
    Control n (fun s : Site n => normal (boostPair s.M s.E)) Site.normalRate := by
  have ha := (CoeffBound.regular_part (boost_control n)).shape
  have hb := CoeffBound.shape_part (shear_control n)
  have ht := CoeffBound.shape_part (trace_control n)
  have hw := (light_control n 1 (by decide)).of_light.to_normal
  have hh := (hw.sub (ht.normal_pair ha)).sub (hb.normal_pair ha.cnj)
  apply (hh.add (ha.of_shape.to_normal.smooth rho_coeff)).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,s.fields.fixed] with y hy he
  rw [normal,← he,N_boost hy s.fields.vacuum,trace_entry hy]
  simp only [Site.curvature,Site.connection]
  ring

theorem expansion_normal (n : ℕ) :
    Control n (fun s : Site n => normal (U1.trace.deviation s.M s.E)) Site.normalRate := by
  have hb := CoeffBound.shape_part (shear_control n)
  have ht := CoeffBound.shape_part (trace_control n)
  have hh := ((ht.of_shape.to_normal.smooth rho_coeff).factor 2).sub (ht.normal_pair ht)
  apply (hh.sub (hb.normal_pair hb.cnj)).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,s.fields.trace_source] with y hy he
  rw [normal,D_congr (U1.trace_germ hy)]
  exact he.symm

theorem outgoing_normal (n : ℕ) :
    Control n (fun s : Site n => normal (U1.outPart s.M s.E)) Site.normalRate := by
  have ha := (out_control n).shape
  have hb := CoeffBound.shape_part (shear_control n)
  have ht := CoeffBound.shape_part (trace_control n)
  have hw := (light_control n 2 (by decide)).of_light.to_normal
  have hh := (hw.cnj.sub (ht.normal_pair ha)).sub
    (hb.cnj.normal_pair (out_shear_control n).shape)
  have hv := hh.sub (ht.of_shape.to_normal.smooth rho_coeff)
  apply (hv.add (ha.of_shape.to_normal.smooth rho_coeff)).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,patch_open.eventually_mem s.fields.inside,
    s.fields.fixed] with y hy hx he
  exact (N_outPart hy hx s.fields.vacuum he).symm

end Vacuum.Geometry.Spin.Spherical.Calc
