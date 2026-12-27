module

public import Vacuum.Geometry.SpinTransport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The one-sided correction of pair 1 in MS-2a. These are equations for
actual differentiated curvature fields. In the second equation the
right-hand side has no W₀. In the first equation the only new derivative
is m(P), which uses no derivative along L of the correction.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex

variable (M : Lorentz) (E : Tetrad) (x : Vec)

def correction : ℂ := Cbar M E x * Bm M E x

def corrected : ℂ := W M E x 2 - correction M E x

def mD (f : Vec → ℂ) : ℂ := D (E 2 x) f x + I * D (E 3 x) f x

def barMD (f : Vec → ℂ) : ℂ := D (E 2 x) f x - I * D (E 3 x) f x

def correctedSource : ℂ :=
  -2 * onBarM M E x Coefficients.A * W M E x 1 -
    3 * (↑(trN M E x)/2) * W M E x 2 +
    mixed M E x / 2 * Bm M E x + ↑(trN M E x) * correction M E x

variable {M E x}

theorem FrameTwo.correction_diff (h : FrameTwo M E x) :
    DifferentiableAt ℝ (correction M E) x := h.Cbar_diff.fun_mul h.Bm_diff

theorem FrameTwo.corrected_diff (h : FrameTwo M E x) (h₃ : ContDiffAt ℝ 3 M.g x) :
    DifferentiableAt ℝ (corrected M E) x :=
  (h.W_diff h₃ 2).fun_sub h.correction_diff

theorem D_product {𝕂 : Type*} [NormedCommRing 𝕂] [NormedAlgebra ℝ 𝕂]
    {f g : Vec → 𝕂} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : Vec) :
    D u (fun y => f y * g y) x = D u f x * g x + f x * D u g x := by
  unfold D
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

/-- Second identity of (2), with (3) substituted. -/
theorem OpticalAt.correction_identity (h : OpticalAt M E x) (hv : M.IsVacuum) :
    -Cbar M E x * W M E x 0 = D (E 0 x) (correction M E) x +
      mixed M E x / 2 * Bm M E x + ↑(trN M E x) * correction M E x := by
  unfold correction
  rw [D_product h.Cbar_diff h.Bm_diff,h.N_Cbar hv,h.N_Bm hv]
  ring

/-- The corrected equation with principal L derivative on W₁. -/
theorem OpticalAt.corrected_L (h : OpticalAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) :
    dW M E x (E 1 x) 1 - mD E x (corrected M E) =
      TL M E x 1 - Tm M E x 2 + mD E x (correction M E) := by
  have e := (h.bianchi_pairs hv h₃ h.parallel_here 1).1
  change dW M E x (E 1 x) 1 - mW M E x 2 = TL M E x 1 - Tm M E x 2 at e
  unfold mW dW at e
  unfold corrected mD dW
  rw [D_sub _ (h.W_diff h₃ 2) h.correction_diff,D_sub _ (h.W_diff h₃ 2) h.correction_diff]
  linear_combination e

/-- The corrected equation with principal N derivative on W₂−P. -/
theorem OpticalAt.corrected_N (h : OpticalAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) :
    D (E 0 x) (corrected M E) x - barMW M E x 1 = correctedSource M E x := by
  have e := (h.bianchi_pairs hv h₃ h.parallel_here 1).2
  change dW M E x (E 0 x) 2 - barMW M E x 1 = -TbarM M E x 1 at e
  unfold TbarM dW at e
  rw [Cbar_entry,h.Bbar_entry] at e
  norm_num [term,next,prev] at e
  unfold corrected correctedSource
  rw [D_sub _ (h.W_diff h₃ 2) h.correction_diff]
  linear_combination e + h.correction_identity hv

theorem OpticalAt.corrected_pair (h : OpticalAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) :
    dW M E x (E 1 x) 1 - mD E x (corrected M E) =
      TL M E x 1 - Tm M E x 2 + mD E x (correction M E) ∧
    D (E 0 x) (corrected M E) x - barMW M E x 1 = correctedSource M E x :=
  ⟨h.corrected_L hv h₃,h.corrected_N hv h₃⟩

end Vacuum.Geometry.Spin
