module

public import Vacuum.Geometry.FrameForces

/-!
Apply the normal equations on germs to each of the actual
frame fields on a smooth repaired shell, in the affine gauge.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set Filter
open scoped Topology

variable {K : Set Vec}

abbrev constantOne : Scalar := fun _ => 1

theorem no_multiplier : Multiplier constantOne constantOne :=
  ⟨Calc.coeff.constant _,Calc.coeff.constant _,fun _ _ => one_mul _⟩

namespace SourcePoint

theorem spin_step (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    CanTransport n K deltaSpin radialOne (beforeFrame n) := by
  have hh : FrameRate (fun s : SourcePoint n K => force deltaSpin radialOne s) := by
    apply ((spin_force n hc hk).smooth one_multiplier.forward hc hk (fun s => s.mem)).congr
    intro s
    filter_upwards [s.classical.optical.optical_near,s.classical.fixed,
      Calc.patch_open.eventually_mem s.classical.inside,s.steady] with y ho hu hy hs
    exact (N_delta_spin ho s.classical.vacuum hu hy hs).symm
  exact weighted hh

theorem coord_step (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (j : Slot) :
    CanTransport n K (fun _ E f z => deltaCoord E f z j) radialOne (beforeFrame n) := by
  have hh : FrameRate (fun s : SourcePoint n K =>
      force (fun _ E f z => deltaCoord E f z j) radialOne s) := by
    apply ((coord_force n hc hk j).smooth one_multiplier.forward hc hk (fun s => s.mem)).congr
    intro s
    filter_upwards [s.classical.optical.optical_near,eventually_eventually_nhds.mpr
      s.classical.fixed,Calc.patch_open.eventually_mem s.classical.inside,s.steady]
      with y ho hu hy hs
    exact (N_delta_angular ho hu hy hs j).symm
  exact weighted hh

theorem long_step (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    CanTransport n K deltaLong constantOne (beforeFrame n) := by
  have hh : FrameRate (fun s : SourcePoint n K => force deltaLong constantOne s) := by
    apply (long_force n hc hk).congr
    intro s
    filter_upwards [s.classical.optical.optical_near,s.classical.fixed,s.steady] with y ho hu hs
    simpa only [force,constantOne,one_mul] using
      (N_delta_long ho s.classical.vacuum hu hs).symm
  exact weighted hh

theorem shift_step (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (j : Slot) :
    CanTransport n K (fun _ E f z => deltaLongCoord E f z j) constantOne (beforeShift n) := by
  have hh : ShiftRate (fun s : SourcePoint n K =>
      force (fun _ E f z => deltaLongCoord E f z j) constantOne s) := by
    apply (shift_force n hc hk j).congr
    intro s
    filter_upwards [s.classical.optical.optical_near,eventually_eventually_nhds.mpr
      s.classical.fixed,s.steady] with y ho hu hs
    simpa only [force,constantOne,one_mul] using (N_delta_longCoord ho hu hs j).symm
  exact weighted hh

end SourcePoint
end Vacuum.Geometry.Spin.Spherical.Round
