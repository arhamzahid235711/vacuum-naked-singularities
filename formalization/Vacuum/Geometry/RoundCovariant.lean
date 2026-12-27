module

public import Vacuum.Geometry.RoundChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The connection on a spin-m angular component. Directional derivatives
are those of the actual stereographic plane. The commutator follows
from the sign of the computed rotation curvature, and the Hermitian
product is differentiated without a connection error.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex
open scoped ComplexConjugate

def twist (m : ℝ) (i : Fin 2) (z : Point) : ℂ := m * I * rotation i z

def cov (m : ℝ) (i : Fin 2) (f : Section) (z : Point) :=
  D (dir i) f z + twist m i z * f z

def pairing (f g : Section) (z : Point) := conj (f z) * g z

variable {f g : Section} {z : Point} {n : WithTop ℕ∞}

theorem twist_reg (m : ℝ) (i : Fin 2) (z : Point) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (twist m i) z :=
  contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp z (rotation_reg i z n))

theorem twist_diff (m : ℝ) (i : Fin 2) (z : Point) : DifferentiableAt ℝ (twist m i) z :=
  (twist_reg _ _ _ 1).differentiableAt one_ne_zero

theorem d_twist (m : ℝ) (i : Fin 2) (z a : Point) :
    D a (twist m i) z = m * I * D a (rotation i) z := by
  let L : ℝ →L[ℝ] ℂ := ((m:ℂ)*I) • ofRealCLM
  have he := (rotation_reg i z 1).differentiableAt one_ne_zero
  exact DFunLike.congr_fun (L.hasFDerivAt.comp z he.hasFDerivAt).fderiv a

theorem cov_reg (m : ℝ) (i : Fin 2) (h : ContDiffAt ℝ (n+1) f z) :
    ContDiffAt ℝ n (cov m i f) z :=
  (D_regular (dir i) h le_rfl).add ((twist_reg _ _ _ _).mul (h.of_le (by simp)))

theorem cov_diff (m : ℝ) (i : Fin 2) (h : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (cov m i f) z :=
  (D_diff (dir i) h).fun_add ((twist_diff _ _ _).fun_mul (h.differentiableAt (by simp)))

theorem d_cov (m : ℝ) (i : Fin 2) (a : Point) (h : ContDiffAt ℝ 2 f z) :
    D a (cov m i f) z = D a (D (dir i) f) z +
      (m * I * D a (rotation i) z * f z + twist m i z * D a f z) := by
  have hh := h.differentiableAt (by simp)
  unfold cov
  rw [D_add _ (D_diff (dir i) h) ((twist_diff m i z).fun_mul hh),
    product (twist_diff m i z) hh,d_twist]

theorem commutator (m : ℝ) (h : ContDiffAt ℝ 2 f z) :
    cov m 0 (cov m 1 f) z - cov m 1 (cov m 0 f) z = -m * I * scale z ^ 2 * f z := by
  have hh : ↑(D (dir 0) (rotation 1) z : ℝ) - ↑(D (dir 1) (rotation 0) z : ℝ) =
      -(scale z:ℂ)^2 := by rw [← ofReal_sub,curvature,ofReal_neg,ofReal_pow]
  change D (dir 0) (cov m 1 f) z + twist m 0 z * cov m 1 f z -
    (D (dir 1) (cov m 0 f) z + twist m 1 z * cov m 0 f z) = _
  rw [d_cov _ _ _ h,d_cov _ _ _ h,D_swap _ _ h,cov,cov]
  linear_combination (m : ℂ) * I * f z * hh

theorem d_pairing (m : ℝ) (i : Fin 2) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    D (dir i) (pairing f g) z = conj (cov m i f z) * g z + conj (f z) * cov m i g z := by
  have he : D (dir i) (fun y => conj (f y)) z = conj (D (dir i) f z) :=
    DFunLike.congr_fun (conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv _
  have ht : DifferentiableAt ℝ (fun y => conj (f y)) z := conjCLE.differentiableAt.comp z hf
  unfold pairing
  rw [product ht hg,he]
  simp only [cov,twist,map_add,map_mul,conj_I,conj_ofReal]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
