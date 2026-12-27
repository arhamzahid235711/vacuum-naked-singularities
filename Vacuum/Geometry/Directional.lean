module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! Directional differentiation in charts, in constant parameter directions. -/
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

variable {P V W U : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Derivative in the constant direction a. -/
def D (a : P) (f : P → V) (x : P) : V := fderiv ℝ f x a

theorem D_congr {x : P} {f g : P → V} (h : f =ᶠ[𝓝 x] g) (a : P) :
    D a f x = D a g x := by
  exact DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) a

@[simp] theorem D_const (a : P) (v : V) (x : P) :
    D a (fun _ => v) x = 0 := by simp [D]

@[simp] theorem D_id (a x : P) : D a id x = a := by simp [D]

theorem D_add {x : P} {f g : P → V} (a : P)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D a (fun y => f y + g y) x = D a f x + D a g x := by
  unfold D
  exact DFunLike.congr_fun (fderiv_add hf hg) a

theorem D_sub {x : P} {f g : P → V} (a : P)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D a (fun y => f y - g y) x = D a f x - D a g x := by
  unfold D
  exact DFunLike.congr_fun (fderiv_sub hf hg) a

theorem D_comp {x : P} {f : P → V} {g : V → W} (a : P)
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    D a (g ∘ f) x = D (D a f x) g (f x) := by
  unfold D
  rw [fderiv_comp x hg hf]
  rfl

theorem D_apply {x : P} {A : P → V →L[ℝ] W} {f : P → V} (a : P)
    (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) :
    D a (fun y => A y (f y)) x = D a A x (f x) + A x (D a f x) := by
  unfold D
  rw [fderiv_clm_apply hA hf, add_comm]
  rfl

theorem D_apply_const {x : P} {A : P → V →L[ℝ] W} (a : P)
    (hA : DifferentiableAt ℝ A x) (v : V) :
    D a (fun y => A y v) x = D a A x v := by
  simpa using D_apply a hA (differentiableAt_const v)

theorem D_apply₂ {x : P} {A : P → V →L[ℝ] W →L[ℝ] U} {f : P → V} {g : P → W}
    (a : P) (hA : DifferentiableAt ℝ A x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D a (fun y => A y (f y) (g y)) x =
      D a A x (f x) (g x) + A x (D a f x) (g x) + A x (f x) (D a g x) := by
  rw [D_apply a (hA.clm_apply hf) hg, D_apply a hA hf]
  rfl

theorem D_apply₂_const {x : P} {A : P → V →L[ℝ] W →L[ℝ] U}
    (a : P) (hA : DifferentiableAt ℝ A x) (v : V) (w : W) :
    D a (fun y => A y v w) x = D a A x v w := by
  simpa using D_apply₂ a hA (differentiableAt_const v) (differentiableAt_const w)

theorem D_regular {x : P} {f : P → V} (a : P) {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (D a f) x :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

theorem D_diff {x : P} {f : P → V} (a : P) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (D a f) x :=
  (D_regular a hf (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem D_swap {x : P} {f : P → V} (a b : P) (hf : ContDiffAt ℝ 2 f x) :
    D a (D b f) x = D b (D a f) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (D_apply_const a hd b).trans
    ((hf.isSymmSndFDerivAt (by simp) a b).trans (D_apply_const b hd a).symm)

end Vacuum.Geometry
