module

public import Vacuum.Cap.PhysicalSources

/-! Continuity needed in integrating the physical comparison costs
on the closed stereographic squares away from the edge. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face.Sample

open Geometry Spin Shell Complex Spherical Calc Round Filter
open scoped Topology

variable {P : Face} {x : Vec} {n : ℕ} {ε : ℝ}

private theorem angular_cont {f : Scalar} (h : ContDiffAt ℝ 1 f x) :
    ContinuousAt (angular f) x := by
  have hc : ContDiffAt ℝ (↑(0+1:ℕ)) f x := by simpa using h
  rw [← base_angular]
  exact (sumSq_cont (du_reg hc 2)).add (sumSq_cont (du_reg hc 3))

variable (h : P.Sample n x ε)
include h

theorem entry_reg (j : Entry) : ContDiffAt ℝ 1 (P.entry j) x := by
  have he := (h.left.chart.entry_reg j).sub (h.right.chart.entry_reg j)
  exact he.of_le (by exact_mod_cast h.left.order)

theorem velocity_cont (i j : Slot) : ContinuousAt (P.drift i j) x :=
  (h.left.chart.velocity_reg i j).continuousAt.sub (h.right.chart.velocity_reg i j).continuousAt

theorem gap_cont : ContinuousAt P.difference x := by
  have hc : ContinuousAt (connectionGap P.M P.N P.E P.F) x := by
    unfold connectionGap
    apply tendsto_finsetSum (f:=fun i y => normSq (scaledField P.M P.E i y -
      scaledField P.N P.F i y))
    intro i _
    have hd := (radial_reg (n:=0) i.exponent h.left.chart.inside h.left.chart.off).continuousAt
    exact continuous_normSq.continuousAt.comp ((hd.mul (h.left.chart.entry_reg i).continuousAt).sub
      (hd.mul (h.right.chart.entry_reg i).continuousAt))
  refine hc.add ?_
  unfold frameGapSum
  apply tendsto_finsetSum (f:=fun p : Slot × Slot => fun y => P.drift p.1 p.2 y ^ 2)
  exact fun p _ => (h.velocity_cont p.1 p.2).pow 2

theorem wave_cont (i : Fin 5) : ContinuousAt (P.wave i) x :=
  (continuousAt_pi.mp h.left.chart.W_reg.continuousAt i).sub
    (continuousAt_pi.mp h.right.chart.W_reg.continuousAt i)

theorem curvature_cont : ContinuousAt P.curvature x := by
  have hw (i : Fin 5) := continuous_normSq.continuousAt.comp (h.wave_cont i)
  have hp := (mag_reg (n:=0) (4/3) h.left.chart.inside h.left.chart.off).continuousAt
  have hs := (mag_reg (n:=0) (-(1/2)) h.left.chart.inside h.left.chart.off).continuousAt
  exact ((hp.mul (hw 0)).add (hw 1)).add (hs.mul (((hw 2).add (hw 3)).add (hw 4)))

theorem boost_germ : P.boost =ᶠ[𝓝 x] fun y => -P.entry .BL y := by
  filter_upwards [h.left.chart.optical.optical_near,h.right.chart.optical.optical_near]
    with y hy gy
  simp only [boost,entry,Pi.sub_apply,boost_entry hy,boost_entry gy]
  ring

theorem traceN_germ : P.traceN =ᶠ[𝓝 x] P.entry .Bbar := by
  filter_upwards [h.left.chart.optical.optical_near,h.right.chart.optical.optical_near]
    with y hy gy
  change ↑(trN P.M P.E y)/2 - (↑(trN P.N P.F y)/2 : ℂ) =
    (onBarM P.M P.E y Coefficients.B + rho y) - (onBarM P.N P.F y Coefficients.B + rho y)
  rw [hy.Bbar_entry,gy.Bbar_entry,add_sub_add_right_eq_sub]

omit h in
theorem traceL_entry (P : Face) : P.traceL = P.entry .Cm := by
  funext y
  change onM P.M P.E y Coefficients.C - onM P.N P.F y Coefficients.C =
    (onM P.M P.E y Coefficients.C - rho y) - (onM P.N P.F y Coefficients.C - rho y)
  rw [sub_sub_sub_cancel_right]

theorem traceN_reg : ContDiffAt ℝ 1 P.traceN x :=
  (h.entry_reg .Bbar).congr_of_eventuallyEq h.traceN_germ

theorem traceL_reg : ContDiffAt ℝ 1 P.traceL x := by
  rw [traceL_entry]
  exact h.entry_reg .Cm

theorem first_cont : ContinuousAt P.first x :=
  ((continuous_normSq.continuousAt.comp
    ((h.entry_reg .BL).continuousAt.neg.congr_of_eventuallyEq h.boost_germ)).add
    ((h.velocity_cont 2 0).pow 2)).add ((h.velocity_cont 3 0).pow 2)

theorem gradients_cont : ContinuousAt P.gradients x :=
  (((angular_cont (h.entry_reg .Bm)).add (angular_cont h.traceN_reg)).add
    (angular_cont (h.entry_reg .Cbar))).add (angular_cont h.traceL_reg)

theorem weighted_cont : ContinuousAt P.weighted x := by
  have hw := (mag_reg (n:=0) (-(1/3)) h.left.chart.inside h.left.chart.off).continuousAt
  exact (hw.pow 2).mul h.gap_cont

theorem control_cont : ContinuousAt (fun y => P.rawControl y ε) x :=
  (h.curvature_cont.add (continuousAt_const.mul (h.weighted_cont.add h.gradients_cont))).add
    h.first_cont

end Vacuum.Cap.Comparison.Face.Sample
