module

public import Vacuum.Geometry.RoundTiltSource
import Mathlib.Tactic.Ring

/-!
The complete screen part of (G2)–(G3) in the same complex
variables as the elliptic estimates. There are no ordinary
derivatives of curvature on the right and only the incoming
shear sees W₀. Both the trace and twist of the outgoing second
form are retained.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex
open scoped ComplexConjugate

def transverse (M : Lorentz) (E : Tetrad) (x : Vec) : ℂ :=
  ⟨rot M E 1 1 2 x,rot M E 1 1 3 x⟩

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem N_incoming (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (shapeScalar M E 0) x =
      -(shapeScalar M E 0 x)^2 - Bm M E x * conj (Bm M E x) := by
  rw [h.d_scalar]
  simp only [h.transport,h.here.table hv]
  apply Complex.ext <;> simp [write,code,table,shapeScalar,Bm,mul_re,mul_im,sq,
    h.rot_symm 3 2] <;> ring

theorem N_shear (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (Bm M E) x =
      -W M E x 0 - 2 * shapeScalar M E 0 x * Bm M E x := by
  rw [h.N_Bm hv,h.scalarN_eq]
  ring

theorem N_boost (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (boostPair M E) x =
      W M E x 1 - shapeScalar M E 0 x * boostPair M E x -
        Bm M E x * conj (boostPair M E x) := by
  have hh (i : Slot) : DifferentiableAt ℝ (boost M E i) x :=
    div_diff (h.rot_diff i 0 1).neg 2
  unfold boostPair
  rw [D_mk (hh 2) (hh 3),h.D_boost,h.D_boost]
  simp only [h.transport,h.here.table hv]
  apply Complex.ext <;> simp [write,code,table,shapeScalar,Bm,boost,mul_re,mul_im,
    h.rot_symm 3 2] <;> ring

theorem N_spin (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (screenSpin M E) x =
      conj (W M E x 1) - shapeScalar M E 0 x * screenSpin M E x +
        conj (Bm M E x) * conj (screenSpin M E x) := by
  unfold screenSpin
  rw [D_mk (h.rot_diff 3 2 3) (h.rot_diff 2 2 3)]
  simp only [h.transport,h.here.table hv]
  apply Complex.ext <;> simp [write,code,table,shapeScalar,Bm,mul_re,mul_im,
    h.rot_symm 3 2] <;> ring

theorem N_outgoing (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (shapeScalar M E 1) x =
      conj (W M E x 2) - shapeScalar M E 0 x * shapeScalar M E 1 x -
        conj (Bm M E x) * shapeShear M E 1 x := by
  rw [h.d_scalar]
  simp only [h.transport,h.here.table hv]
  apply Complex.ext <;> simp [write,code,table,shapeScalar,shapeShear,Bm,mul_re,mul_im,
    h.rot_symm 3 2] <;> ring

theorem N_outgoing_shear (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (shapeShear M E 1) x =
      -shapeScalar M E 0 x * shapeShear M E 1 x - Bm M E x * shapeScalar M E 1 x := by
  rw [h.d_shear]
  simp only [h.transport,h.here.table hv]
  apply Complex.ext <;> simp [write,code,table,shapeScalar,shapeShear,Bm,mul_re,mul_im,
    h.rot_symm 3 2] <;> ring

theorem N_transverse (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (transverse M E) x =
      2 * conj (W M E x 3) + 2 * (shapeScalar M E 1 x * boostPair M E x +
        shapeShear M E 1 x * conj (boostPair M E x)) := by
  unfold transverse
  rw [D_mk (h.rot_diff 1 1 2) (h.rot_diff 1 1 3)]
  simp only [h.transport,h.here.table hv,h.nL]
  apply Complex.ext <;> simp [write,code,table,shapeScalar,shapeShear,boostPair,mul_re,mul_im] <;> ring

end Vacuum.Geometry.Spin.Spherical.Round
