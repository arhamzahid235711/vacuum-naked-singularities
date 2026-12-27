module

public import Vacuum.Geometry.RayConnection
public import Vacuum.Geometry.BilinearControl
import Mathlib.Tactic.Ring

/-!
The only two entries requiring the singular signed primitives have
these exact sources. In particular C_L sees W₃ and the regular boost,
never W₀. The proof keeps the imaginary part of the outgoing trace.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex Filter
open scoped ComplexConjugate Topology

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ}

theorem boost_entry (h : OpticalAt M E x) :
    boostPair M E x = -connectionField M E .BL x := by
  change boostPair M E x = -(⟨rot M E 1 0 2 x/2,rot M E 1 0 3 x/2⟩ : ℂ)
  apply Complex.ext <;> simp [boostPair,h.nL] <;> ring

theorem trace_entry (h : OpticalAt M E x) :
    shapeScalar M E 0 x = connectionField M E .Bbar x - rho x := by
  rw [h.scalarN_eq,← h.Bbar_entry]
  exact (add_sub_cancel_right _ (rho x)).symm

theorem transverse_entry (M : Lorentz) (E : Tetrad) :
    connectionField M E .CL = fun y => (1/2:ℂ) * conj (Round.transverse M E y) := by
  funext y
  change (⟨rot M E 1 1 2 y/2,-rot M E 1 1 3 y/2⟩ : ℂ) = _
  apply Complex.ext <;> simp [Round.transverse] <;> ring

theorem transverse_derivative (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (connectionField M E .CL) x =
      W M E x 3 - (rho x * conj (connectionField M E .BL x) +
        connectionField M E .Cm x * conj (connectionField M E .BL x) +
        connectionField M E .Cbar x * connectionField M E .BL x) := by
  have ht : DifferentiableAt ℝ (Round.transverse M E) x :=
    mk_diff (h.rot_diff 1 1 2) (h.rot_diff 1 1 3)
  rw [transverse_entry,D_product (differentiableAt_const _) (cnj_diff ht),D_const,D_cnj ht,
    Round.N_transverse h hv,boost_entry h,scalarL_eq,shearL_eq]
  change _ = W M E x 3 - (rho x * conj (connectionField M E .BL x) +
    (onM M E x Coefficients.C - rho x) * conj (connectionField M E .BL x) +
    Cbar M E x * connectionField M E .BL x)
  simp only [map_add,map_mul,map_ofNat,starRingEnd_self_apply,map_neg]
  ring

theorem ClassicalAt.incoming_source (h : ClassicalAt M E n x) :
    normal (Bm M E) =ᶠ[𝓝 x] fun y => -W M E y 0 + 2 * (rho y * Bm M E y) -
      2 * (connectionField M E .Bbar y * Bm M E y) := by
  filter_upwards [h.optical.optical_near,h.fixed] with y hy h0
  unfold normal
  rw [← h0,Round.N_shear hy h.vacuum,trace_entry hy]
  ring

theorem ClassicalAt.transverse_source (h : ClassicalAt M E n x) :
    normal (connectionField M E .CL) =ᶠ[𝓝 x] fun y =>
      W M E y 3 - (rho y * conj (connectionField M E .BL y) +
        connectionField M E .Cm y * conj (connectionField M E .BL y) +
        connectionField M E .Cbar y * connectionField M E .BL y) := by
  filter_upwards [h.optical.optical_near,h.fixed] with y hy h0
  unfold normal
  rw [← h0,transverse_derivative hy h.vacuum]

end Vacuum.Geometry.Spin.Spherical.Calc
