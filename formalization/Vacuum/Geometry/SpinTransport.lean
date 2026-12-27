module

public import Vacuum.Geometry.ParallelFrame
public import Vacuum.Geometry.SpinBianchi
import Mathlib.Tactic.Ring

/-!
The two complex trace-free parts in the real frame. The proof of the
incoming shear transport uses the Weyl table, so the absence of Weyl
terms in the equation for C_{m̄} requires no additional hypothesis.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex

variable (M : Lorentz) (E : Tetrad)

/-- Bₘ, the symmetric trace-free part of n. -/
def Bm (x : Vec) : ℂ :=
  ⟨(rot M E 2 0 2 x - rot M E 3 0 3 x) / 2, (rot M E 2 0 3 x + rot M E 3 0 2 x) / 2⟩

/-- C_{m̄}, the symmetric trace-free part of l with the opposite phase. -/
def Cbar (x : Vec) : ℂ :=
  ⟨(rot M E 2 1 2 x - rot M E 3 1 3 x) / 2, -(rot M E 2 1 3 x + rot M E 3 1 2 x) / 2⟩

/-- ∑ᵢ n(m̄,eᵢ) l(eᵢ,m̄). Neither symmetry nor integrability of l is imposed. -/
def mixed (x : Vec) : ℂ :=
  (⟨rot M E 2 0 2 x,-rot M E 3 0 2 x⟩:ℂ) * ⟨rot M E 2 1 2 x,-rot M E 2 1 3 x⟩ +
    (⟨rot M E 2 0 3 x,-rot M E 3 0 3 x⟩:ℂ) * ⟨rot M E 3 1 2 x,-rot M E 3 1 3 x⟩

theorem Bm_entry (x : Vec) : onM M E x Coefficients.B = Bm M E x := by
  apply Complex.ext <;> simp [onM,coeff,Coefficients.B,Bm,rot] <;> ring

theorem Cbar_entry (x : Vec) : onBarM M E x Coefficients.C = Cbar M E x := by
  apply Complex.ext <;> simp [onBarM,coeff,Coefficients.C,Cbar,rot] <;> ring

variable {M E} {x : Vec}

theorem OpticalAt.Bbar_entry (h : OpticalAt M E x) :
    onBarM M E x Coefficients.B = ↑(trN M E x)/2 := by
  have eq := h.rot_symm 3 2
  unfold rot at eq
  apply Complex.ext <;> simp [onBarM,coeff,Coefficients.B,trN,rot,eq]
  ring

theorem FrameTwo.Bm_diff (h : FrameTwo M E x) : DifferentiableAt ℝ (Bm M E) x :=
  mk_diff (div_diff ((h.rot_diff 2 0 2).fun_sub (h.rot_diff 3 0 3)) 2)
    (div_diff ((h.rot_diff 2 0 3).fun_add (h.rot_diff 3 0 2)) 2)

theorem FrameTwo.Cbar_diff (h : FrameTwo M E x) : DifferentiableAt ℝ (Cbar M E) x :=
  mk_diff (div_diff ((h.rot_diff 2 1 2).fun_sub (h.rot_diff 3 1 3)) 2)
    (div_diff ((h.rot_diff 2 1 3).fun_add (h.rot_diff 3 1 2)).neg 2)

/-- First identity of (2). -/
theorem OpticalAt.N_Bm (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (Bm M E) x = -W M E x 0 - ↑(trN M E x) * Bm M E x := by
  have h₁ := (h.rot_diff 2 0 2).fun_sub (h.rot_diff 3 0 3)
  have h₂ := (h.rot_diff 2 0 3).fun_add (h.rot_diff 3 0 2)
  unfold Bm
  rw [D_mk (div_diff h₁ 2) (div_diff h₂ 2),D_div h₁,D_div h₂,
    D_sub _ (h.rot_diff 2 0 2) (h.rot_diff 3 0 3),
    D_add _ (h.rot_diff 2 0 3) (h.rot_diff 3 0 2)]
  simp only [h.transport,h.here.table hv]
  apply Complex.ext <;> simp [write,code,table,trN,mul_re,mul_im] <;> ring

/-- Identity (3), including the cancellation of all curvature terms. -/
theorem OpticalAt.N_Cbar (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (Cbar M E) x = -mixed M E x / 2 := by
  have h₁ := (h.rot_diff 2 1 2).fun_sub (h.rot_diff 3 1 3)
  have h₂ : DifferentiableAt ℝ (fun y => -(rot M E 2 1 3 y + rot M E 3 1 2 y)) x :=
    ((h.rot_diff 2 1 3).fun_add (h.rot_diff 3 1 2)).neg
  unfold Cbar
  rw [D_mk (div_diff h₁ 2) (div_diff h₂ 2),D_div h₁,D_div h₂,D_neg_real,
    D_sub _ (h.rot_diff 2 1 2) (h.rot_diff 3 1 3),
    D_add _ (h.rot_diff 2 1 3) (h.rot_diff 3 1 2)]
  simp only [h.transport,h.here.table hv]
  apply Complex.ext <;> simp [write,code,table,mixed,mul_re,mul_im] <;> ring

end Vacuum.Geometry.Spin
