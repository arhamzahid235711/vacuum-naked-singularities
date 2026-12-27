module

public import Vacuum.Geometry.TraceUniform
public import Vacuum.Cap.Patches
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Actual coordinate derivatives of the trace fields. Differentiation
is in the genuine angular and affine labels. The only singular bound
is on the one transverse derivative in Cap.Patch true.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex Filter Set
open scoped Topology

variable {x : Vec} {f : Scalar} {k n : ℕ} {w : List Slot}

theorem jet_tangent (L : ℂ →L[ℝ] ℝ) (hf : ContDiffAt ℝ n f x) (hw : 0 ∉ w)
    (hi : w.length ≤ n) : Cap.jet w (L ∘ f) x = L (iter w f x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have ht : w.length < n := hi
    have he : Cap.jet w (L ∘ f) =ᶠ[𝓝 x] L ∘ iter w f := by
      filter_upwards [hf.eventually (Inputs.finite _)] with y hy
      exact ih hy (fun h => hw (List.mem_cons_of_mem _ h)) ht.le
    have h₀ : i ≠ 0 := fun h => hw (List.mem_cons.mpr (.inl h.symm))
    rw [Cap.jet_cons,D_congr he,iter,du,conormal,ite_eq_right h₀]
    exact DFunLike.congr_fun (L.hasFDerivAt.comp x (iter_diff w hf ht).hasFDerivAt).fderiv _

theorem jet_normal (L : ℂ →L[ℝ] ℝ) (hf : ContDiffAt ℝ n f x) (hw : 0 ∉ w)
    (hi : w.length < n) :
    D (axis 0) (Cap.jet w (L ∘ f)) x = L (normal (iter w f) x) := by
  have he : Cap.jet w (L ∘ f) =ᶠ[𝓝 x] L ∘ iter w f :=
    (hf.eventually (Inputs.finite _)).mono fun _ hy => jet_tangent L hy hw hi.le
  rw [D_congr he]
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x (iter_diff w hf hi).hasFDerivAt).fderiv _

theorem Annular.normal_factor (h : Annular x) :
    mag (-(1/3)) x ≤ 2*|x 0|^(-1/3:ℝ) := by
  have hv := h.scale.1
  have hp := zero_lt_one.trans_le hv
  have hh : |x 1|^(1/3:ℝ) ≤ 2 := by
    rw [abs_of_pos hp]
    exact (Real.rpow_le_self_of_one_le hv (by norm_num)).trans h.scale.2
  rw [mag,abs_div,Real.div_rpow (abs_nonneg _) (abs_nonneg _),
    Real.rpow_neg (abs_nonneg (x 1)),div_inv_eq_mul,mul_comm,
    show -(1/3:ℝ) = -1/3 by ring]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem normal_point {A : ℝ} (h : Annular x)
    (hp : mag (2/3) x * normSq (f x) ≤ A) :
    ‖f x‖ ≤ 2*Real.sqrt A * (1+|x 0|^(-1/3:ℝ)) := by
  have hq : (mag (1/3) x * ‖f x‖)^2 ≤ A := by
    rw [mul_pow,sq (mag ..),← mag_add h,show (1/3:ℝ)+1/3=2/3 by norm_num,← normSq_eq_norm_sq]
    exact hp
  have he := (Real.le_sqrt_of_sq_le hq)
  have hf := mul_le_mul_of_nonneg_left he (mag_nonneg (-(1/3)) x)
  rw [← mul_assoc,← mag_add h,neg_add_cancel,mag_zero,one_mul] at hf
  apply hf.trans
  have hs := mul_le_mul_of_nonneg_right h.normal_factor (Real.sqrt_nonneg A)
  linarith only [hs,Real.sqrt_nonneg A]

end Vacuum.Geometry.Spin.Spherical.Calc
