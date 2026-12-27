module

public import Vacuum.Geometry.RoundGenerators
import Mathlib.Tactic.Ring

/-!
Exact commutation of the angular Hodge operators with spin Lie
derivatives. Both the raising and lowering operators change the
weight of the Lie derivative, with no lower-order remainder.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex

variable {z : Point} {f : Section}

theorem d_scalar_mul {g : Point → ℝ} (a : Point) (c : ℂ) (hg : DifferentiableAt ℝ g z)
    (hf : DifferentiableAt ℝ f z) :
    D a (fun y => c * (g y : ℂ) * f y) z =
      c * D a g z * f z + c * g z * D a f z := by
  let L : ℝ →L[ℝ] ℂ := c • ofRealCLM
  have hh : DifferentiableAt ℝ (fun y => c * (g y : ℂ)) z := L.differentiableAt.comp z hg
  have he : D a (fun y => c * (g y : ℂ)) z = c * D a g z :=
    DFunLike.congr_fun (L.hasFDerivAt.comp z hg.hasFDerivAt).fderiv _
  rw [product hh hf,he]

theorem d_real_mul {g : Point → ℝ} (a : Point) (hg : DifferentiableAt ℝ g z)
    (hf : DifferentiableAt ℝ f z) :
    D a (fun y => (g y : ℂ) * f y) z =
      ↑(D a g z) * f z + g z * D a f z := by
  simpa using d_scalar_mul a 1 hg hf

theorem d_lie (b : Direction) (m : ℝ) (a : Point) (hf : ContDiffAt ℝ 2 f z) :
    D a (lie b m f) z =
      (↑(D a (X b) z) * D (dir 0) f z + X b z * D a (D (dir 0) f) z) +
      (↑(D a (Y b) z) * D (dir 1) f z + Y b z * D a (D (dir 1) f) z) +
      (m * I * D a (phase b) z * f z + m * I * phase b z * D a f z) := by
  have hx := (X_regular b z 1).differentiableAt one_ne_zero
  have hy := (Y_regular b z 1).differentiableAt one_ne_zero
  have hp := (phase_regular b z 1).differentiableAt one_ne_zero
  have hu := hf.differentiableAt (by simp)
  have h₀ : DifferentiableAt ℝ (fun y => ↑(X b y) * D (dir 0) f y) z :=
    (ofRealCLM.differentiableAt.comp z hx).fun_mul (D_diff _ hf)
  have h₁ : DifferentiableAt ℝ (fun y => ↑(Y b y) * D (dir 1) f y) z :=
    (ofRealCLM.differentiableAt.comp z hy).fun_mul (D_diff _ hf)
  have h₂ : DifferentiableAt ℝ (fun y => m * I * phase b y * f y) z :=
    ((differentiableAt_const _).fun_mul (ofRealCLM.differentiableAt.comp z hp)).fun_mul hu
  unfold lie
  rw [D_add _ (h₀.fun_add h₁) h₂,D_add _ h₀ h₁,d_real_mul _ hx (D_diff _ hf),
    d_real_mul _ hy (D_diff _ hf),d_scalar_mul _ _ hp hu]

theorem d_edth (δ m : ℝ) (a : Point) (hf : ContDiffAt ℝ 2 f z) :
    D a (edth δ m f) z =
      ↑(D a weight z) * (D (dir 0) f z + δ * I * D (dir 1) f z) +
      weight z * (D a (D (dir 0) f) z + δ * I * D a (D (dir 1) f) z) +
      m * ((δ:ℂ) * a 0 + I * a 1) * f z +
      m * ((δ:ℂ) * z 0 + I * z 1) * D a f z := by
  have hw := (weight_reg z 1).differentiableAt one_ne_zero
  have hu := hf.differentiableAt (by simp)
  let L : ℂ →L[ℝ] ℂ := ((δ:ℂ)*I) • ContinuousLinearMap.id ℝ ℂ
  let Q : Point →L[ℝ] ℂ := (m:ℂ) •
    ((δ:ℂ) • ofRealCLM.comp (ContinuousLinearMap.proj 0) +
      I • ofRealCLM.comp (ContinuousLinearMap.proj 1))
  have hh : DifferentiableAt ℝ (fun y => δ * I * D (dir 1) f y) z :=
    L.differentiableAt.comp z (D_diff _ hf)
  have hd := (D_diff (dir 0) hf).fun_add hh
  have he : D a (fun y => δ * I * D (dir 1) f y) z = δ * I * D a (D (dir 1) f) z :=
    DFunLike.congr_fun (L.hasFDerivAt.comp z (D_diff _ hf).hasFDerivAt).fderiv _
  have ht : DifferentiableAt ℝ (fun y : Point => m * ((δ:ℂ) * y 0 + I * y 1)) z :=
    Q.differentiableAt
  have hq : D a (fun y : Point => m * ((δ:ℂ) * y 0 + I * y 1)) z =
      m * ((δ:ℂ) * a 0 + I * a 1) := DFunLike.congr_fun Q.hasFDerivAt.fderiv _
  have hl : DifferentiableAt ℝ (fun y =>
      weight y * (D (dir 0) f y + δ * I * D (dir 1) f y)) z :=
    (ofRealCLM.differentiableAt.comp z hw).fun_mul hd
  unfold edth
  rw [D_add _ hl (ht.fun_mul hu),product ht hu,hq,d_real_mul _ hw hd,D_add _ (D_diff _ hf) hh,he]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
