module

public import Vacuum.Geometry.PairCurrent
import Mathlib.Tactic.Ring

/-!
The divergence of one pair is the exact real pairing with its two
principal equations plus the divergences of the four frame vectors.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex
open scoped ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {x : Vec} {f g : Vec → ℂ}

theorem re_diff (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y).re) x := reCLM.differentiableAt.comp x hf

theorem im_diff (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y).im) x := imCLM.differentiableAt.comp x hf

theorem D_re (hf : DifferentiableAt ℝ f x) (u : Vec) :
    D u (fun y => (f y).re) x = (D u f x).re :=
  DFunLike.congr_fun (reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv u

theorem D_im (hf : DifferentiableAt ℝ f x) (u : Vec) :
    D u (fun y => (f y).im) x = (D u f x).im :=
  DFunLike.congr_fun (imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv u

theorem square_diff (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => normSq (f y)) x := by
  simp only [normSq_apply]
  exact ((re_diff hf).fun_mul (re_diff hf)).fun_add ((im_diff hf).fun_mul (im_diff hf))

theorem D_square (hf : DifferentiableAt ℝ f x) (u : Vec) :
    D u (fun y => normSq (f y)) x = 2 * (conj (f x) * D u f x).re := by
  have hr := re_diff hf
  have hi := im_diff hf
  simp only [normSq_apply]
  rw [D_add _ (hr.fun_mul hr) (hi.fun_mul hi),D_product hr hr,D_product hi hi,
    D_re hf,D_im hf]
  simp
  ring

theorem cnj_diff (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => conj (f y)) x := conjCLE.differentiableAt.comp x hf

theorem D_cnj (hf : DifferentiableAt ℝ f x) (u : Vec) :
    D u (fun y => conj (f y)) x = conj (D u f x) :=
  DFunLike.congr_fun (conjCLE.hasFDerivAt.comp x hf.hasFDerivAt).fderiv u

theorem side₁_diff (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => side₁ (f y) (g y)) x :=
  (differentiableAt_const _).fun_mul (re_diff ((cnj_diff hf).fun_mul hg))

theorem side₂_diff (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => side₂ (f y) (g y)) x :=
  (differentiableAt_const _).fun_mul (im_diff ((cnj_diff hf).fun_mul hg))

theorem D_side₁ (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : Vec) :
    D u (fun y => side₁ (f y) (g y)) x =
      -2 * (conj (D u f x) * g x + conj (f x) * D u g x).re := by
  unfold side₁
  have h := (cnj_diff hf).fun_mul hg
  rw [D_product (differentiableAt_const _) (re_diff h),D_const,D_re h,
    D_product (cnj_diff hf) hg,D_cnj hf,zero_mul,zero_add]

theorem D_side₂ (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : Vec) :
    D u (fun y => side₂ (f y) (g y)) x =
      2 * (conj (D u f x) * g x + conj (f x) * D u g x).im := by
  unfold side₂
  have h := (cnj_diff hf).fun_mul hg
  rw [D_product (differentiableAt_const _) (im_diff h),D_const,D_im h,
    D_product (cnj_diff hf) hg,D_cnj hf,zero_mul,zero_add]

def principalL (E : Tetrad) (f g : Vec → ℂ) (x : Vec) : ℂ := D (E 1 x) f x - mD E x g

def principalN (E : Tetrad) (f g : Vec → ℂ) (x : Vec) : ℂ := D (E 0 x) g x - barMD E x f

def frameTerm (M : Lorentz) (E : Tetrad) (x : Vec) (a b : ℂ) : ℝ :=
  normSq a * M.divergence (E 1) x + normSq b * M.divergence (E 0) x +
    side₁ a b * M.divergence (E 2) x + side₂ a b * M.divergence (E 3) x

def work (a b p q : ℂ) : ℝ := 2*(conj a*p + conj b*q).re

theorem derivative_pair (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (E : Tetrad) :
    D (E 1 x) (fun y => normSq (f y)) x + D (E 0 x) (fun y => normSq (g y)) x +
    D (E 2 x) (fun y => side₁ (f y) (g y)) x + D (E 3 x) (fun y => side₂ (f y) (g y)) x =
      work (f x) (g x) (principalL E f g x) (principalN E f g x) := by
  rw [D_square hf,D_square hg,D_side₁ hf hg,D_side₂ hf hg]
  simp [work,principalL,principalN,mD,barMD]
  ring

theorem FrameAt.current_diff (h : FrameAt M E x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (pairCurrent E f g) x :=
  ((((square_diff hf).fun_smul (h.diff 1)).fun_add ((square_diff hg).fun_smul (h.diff 0))).fun_add
    ((side₁_diff hf hg).fun_smul (h.diff 2))).fun_add ((side₂_diff hf hg).fun_smul (h.diff 3))

theorem FrameAt.pair_divergence (h : FrameAt M E x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    M.divergence (pairCurrent E f g) x =
      frameTerm M E x (f x) (g x) +
      work (f x) (g x) (principalL E f g x) (principalN E f g x) := by
  have hl := square_diff hf
  have hn := square_diff hg
  have h₂ := side₁_diff hf hg
  have h₃ := side₂_diff hf hg
  have ht := (hl.fun_smul (h.diff 1)).fun_add (hn.fun_smul (h.diff 0))
  unfold pairCurrent frameTerm
  rw [M.div_add (ht.fun_add (h₂.fun_smul (h.diff 2))) (h₃.fun_smul (h.diff 3)),
    M.div_add ht (h₂.fun_smul (h.diff 2)),
    M.div_add (hl.fun_smul (h.diff 1)) (hn.fun_smul (h.diff 0)),
    M.div_weight hl (h.diff 1),M.div_weight hn (h.diff 0),
    M.div_weight h₂ (h.diff 2),M.div_weight h₃ (h.diff 3),← derivative_pair hf hg]
  ring

end Vacuum.Geometry.Spin
