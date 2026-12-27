module

public import Vacuum.Geometry.RoundCovariant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Local Hodge identity on a general spin-m field, with the boundary
current written in Euclidean coordinates for the divergence theorem.
The tensor divergence is the spin lowering operator at m=2. At m=0
the same identity separates gradient and rotated gradient.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex
open scoped ComplexConjugate

def lower (m : ℝ) (f : Section) (z : Point) : ℂ :=
  weight z * (cov m 0 f z - I * cov m 1 f z)

def gradient (m : ℝ) (f : Section) (z : Point) :=
  normSq (cov m 0 f z) + normSq (cov m 1 f z)

def density (f : Section) (z : Point) := scale z ^ 2 * normSq (f z)

def potential (m : ℝ) (i : Fin 2) (f : Section) (z : Point) :=
  (pairing f (cov m i f) z).im

def current (m : ℝ) (f : Section) (z : Point) : Point :=
  ![potential m 1 f z, -potential m 0 f z]

def div (X : Point → Point) (z : Point) := ∑ i : Fin 2, D (dir i) X z i

variable {z : Point} {f : Section}

theorem potential_diff (m : ℝ) (i : Fin 2) (h : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (potential m i f) z :=
  imCLM.differentiableAt.comp z
    ((conjCLE.differentiableAt.comp z (h.differentiableAt (by simp))).fun_mul (cov_diff m i h))

theorem d_potential (m : ℝ) (i j : Fin 2) (h : ContDiffAt ℝ 2 f z) :
    D (dir i) (potential m j f) z =
      (conj (cov m i f z) * cov m j f z + conj (f z) * cov m i (cov m j f) z).im := by
  have hh := h.differentiableAt (by simp)
  have hp : DifferentiableAt ℝ (pairing f (cov m j f)) z :=
    (conjCLE.differentiableAt.comp z hh).fun_mul (cov_diff _ _ h)
  have he := DFunLike.congr_fun (imCLM.hasFDerivAt.comp z hp.hasFDerivAt).fderiv (dir i)
  change D (dir i) (potential m j f) z = (D (dir i) (pairing f (cov m j f)) z).im at he
  rw [he,d_pairing m i hh (cov_diff _ _ h)]

theorem current_diff (m : ℝ) (h : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (current m f) z := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact potential_diff _ _ h
  · exact (potential_diff _ _ h).neg

theorem div_eq (m : ℝ) (h : ContDiffAt ℝ 2 f z) :
    div (current m f) z =
      D (dir 0) (potential m 1 f) z - D (dir 1) (potential m 0 f) z := by
  have he (i : Fin 2) : D (dir i) (current m f) z i =
      D (dir i) (fun y => current m f y i) z :=
    (DFunLike.congr_fun ((ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).hasFDerivAt.comp z
      (current_diff m h).hasFDerivAt).fderiv _).symm
  rw [div,Fin.sum_univ_two,he,he,sub_eq_add_neg]
  apply congrArg (D (dir 0) (potential m 1 f) z + ·)
  change D (dir 1) (-potential m 0 f) z = _
  rw [D,D,fderiv_neg]
  rfl

theorem density_lower (m : ℝ) (f : Section) (z : Point) :
    density (lower m f) z = normSq (cov m 0 f z - I * cov m 1 f z) := by
  rw [density,lower,normSq_mul,normSq_ofReal,← sq,← mul_assoc,← mul_pow,
    scale_weight,one_pow,one_mul]

theorem local_hodge (m : ℝ) (h : ContDiffAt ℝ 2 f z) :
    div (current m f) z = density (lower m f) z - gradient m f z - m * density f z := by
  rw [div_eq m h,d_potential _ _ _ h,d_potential _ _ _ h,density_lower]
  have he := congrArg (fun a => (conj (f z) * a).im) (commutator m h)
  simp only [gradient,density,normSq_apply,add_im,sub_re,sub_im,conj_re,conj_im,
    mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,neg_re,neg_im,pow_two] at he ⊢
  linear_combination he

end Vacuum.Geometry.Spin.Spherical.Round
