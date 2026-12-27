module

public import Vacuum.Geometry.TraceControl
import Mathlib.Tactic.Ring

/-!
Exact normal derivatives of the polar terms in the transported
screen and connection. Removing them before estimating absolute
values keeps the defect proportional to the high measurements.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Filter
open scoped Topology ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem N_rho (hx : x ∈ patch) : D (axis 0) rho x = rho x ^ 2 := by
  rw [rho_derivative hx.1]
  simp

theorem N_polarSpin (hx : x ∈ patch) : D (axis 0) polarSpin x = rho x * polarSpin x := by
  have hh := (rho_coeff x hx).differentiableAt (by simp)
  rw [show polarSpin = _ from funext spin_polar,
    D_product hh (spinNumerator_diff x),N_numerator,N_rho hx]
  ring

theorem N_polarCoord (hx : x ∈ patch) (j : Slot) :
    D (axis 0) (screenCoord field j) x = rho x * screenCoord field j x := by
  have hh := (rho_coeff x hx).differentiableAt (by simp)
  have ha := (rawA_coeff x hx).differentiableAt (by simp)
  have hn : D (axis 0) rawA x = 0 := by
    unfold rawA
    rw [D_ofReal (factor_diff _),D_factor]
    simp
  rw [show screenCoord field j = _ from funext (polar_coord j),
    D_product (differentiableAt_const _) (ha.fun_mul hh),D_const,D_product ha hh,hn,N_rho hx]
  ring

theorem N_coordPart (h : OpticalAt M E x) (hx : x ∈ patch)
    (he : E 0 =ᶠ[𝓝 x] fun _ => axis 0) (j : Slot) :
    normal (coordPart E j) x =
      -↑(axis 0 j) * boostPair M E x - connectionField M E .Bbar x * coordPart E j x -
      Bm M E x * conj (coordPart E j x) - screenCoord field j x * connectionField M E .Bbar x -
      conj (screenCoord field j x) * Bm M E x + rho x * coordPart E j x := by
  have hh := (polar_coord_coeff j x hx).differentiableAt (by simp)
  change D (axis 0) (fun y => screenCoord E j y - screenCoord field j y) x = _
  rw [D_sub _ (screen_diff h j) hh,N_screen h he,N_polarCoord hx,trace_entry h]
  simp only [coordPart,Pi.sub_apply,map_sub]
  ring

theorem N_spinPart (h : OpticalAt M E x) (hx : x ∈ patch) (hv : M.IsVacuum)
    (he : E 0 x = axis 0) :
    normal (spinPart M E) x =
      conj (W M E x 1) - connectionField M E .Bbar x * spinPart M E x +
      conj (Bm M E x) * conj (spinPart M E x) - polarSpin x * connectionField M E .Bbar x +
      conj (polarSpin x * Bm M E x) + rho x * spinPart M E x := by
  have hh := (polarSpin_coeff x hx).differentiableAt (by simp)
  change D (axis 0) (fun y => screenSpin M E y - polarSpin y) x = _
  rw [D_sub _ (screenSpin_diff h) hh,N_polarSpin hx,← he,N_spin h hv,trace_entry h]
  simp only [spinPart,Pi.sub_apply,map_sub,map_mul]
  ring

theorem N_outPart (h : OpticalAt M E x) (hx : x ∈ patch) (hv : M.IsVacuum)
    (he : E 0 x = axis 0) :
    normal (U1.outPart M E) x =
      conj (W M E x 2) - connectionField M E .Bbar x * U1.outPart M E x -
      conj (Bm M E x) * shapeShear M E 1 x - rho x * connectionField M E .Bbar x +
      rho x * U1.outPart M E x := by
  have hh := (rho_coeff x hx).differentiableAt (by simp)
  unfold normal U1.outPart
  rw [D_sub _ (h.scalar_diff 1) hh,N_rho hx,← he,N_outgoing h hv,trace_entry h]
  ring

end Vacuum.Geometry.Spin.Spherical.Calc
