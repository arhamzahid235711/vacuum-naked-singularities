module

public import Vacuum.Geometry.IncomingClosed
import Mathlib.Tactic.Ring

/-!
The remaining components of (G2). Combine h_L and the skew
screen connection P_{L23} as the real and imaginary parts of a
single complex variable. The mixed Weyl coefficient then enters
with its precise conjugation. L's coordinate components see
the real part alone.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ComplexConjugate

def longitudinal (M : Lorentz) (E : Tetrad) (x : Vec) : ℂ :=
  ⟨boost M E 1 x,rot M E 1 2 3 x⟩

def longitudinalCoord (E : Tetrad) (j : Slot) (x : Vec) : ℂ := ↑(E 1 x j)

def realTwice (z : ℂ) : ℂ := z + conj z
def imaginaryTwice (z : ℂ) : ℂ := z - conj z

def longProduct (h P : ℂ) : ℂ := 2*h*conj h + imaginaryTwice (h*P)

def longVelocity (h K Y a : ℂ) : ℂ :=
  realTwice (conj h * Y) - 1/2 * realTwice K * a

variable {M : Lorentz} {E : Tetrad} {x : Vec} {f : Vec → ℝ}

theorem ofReal_diff (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (↑(f y) : ℂ)) x :=
  ofRealCLM.differentiableAt.comp x hf

theorem D_ofReal (hf : DifferentiableAt ℝ f x) (a : Vec) :
    D a (fun y => (↑(f y) : ℂ)) x = ↑(D a f x) := by
  change D a (ofRealCLM ∘ f) x = _
  rw [D_comp a ofRealCLM.differentiableAt hf]
  simp [D]

theorem longitudinal_diff (h : OpticalAt M E x) :
    DifferentiableAt ℝ (longitudinal M E) x :=
  mk_diff (div_diff (h.rot_diff 1 0 1).neg 2) (h.rot_diff 1 2 3)

theorem longitudinalCoord_diff (h : OpticalAt M E x) (j : Slot) :
    DifferentiableAt ℝ (longitudinalCoord E j) x :=
  ofReal_diff (differentiableAt_pi.mp (h.diff 1) j)

theorem N_longitudinal (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (longitudinal M E) x =
      2 * conj (W M E x 2) + longProduct (boostPair M E x) (screenSpin M E x) := by
  have hh : DifferentiableAt ℝ (boost M E 1) x := div_diff (h.rot_diff 1 0 1).neg 2
  unfold longitudinal
  rw [D_mk hh (h.rot_diff 1 2 3),h.N_boost_L,h.transport]
  simp only [h.here.table hv,h.nL]
  apply Complex.ext <;> simp [write,code,table,longProduct,imaginaryTwice,boostPair,screenSpin,
    mul_re,mul_im] <;> ring_nf

theorem N_longitudinalCoord (h : OpticalAt M E x)
    (ha : E 0 =ᶠ[𝓝 x] fun _ => axis 0) (j : Slot) :
    D (axis 0) (longitudinalCoord E j) x =
      longVelocity (boostPair M E x) (longitudinal M E x) (screenCoord E j x) ↑(axis 0 j) := by
  have hh : ∀ᶠ y in 𝓝 x, E 0 y = E 0 x := by rwa [ha.self_of_nhds]
  unfold longitudinalCoord
  rw [D_ofReal (differentiableAt_pi.mp (h.diff 1) j),D_component _ _ (h.diff 1),
    ← (show E 0 x = axis 0 from ha.self_of_nhds),h.coordinates _ hh,ha.self_of_nhds,
    h.nL,h.nL]
  apply Complex.ext <;> simp [longVelocity,realTwice,longitudinal,boostPair,screenCoord,
    mul_re,mul_im] <;> ring_nf

end Vacuum.Geometry.Spin.Spherical.Round
