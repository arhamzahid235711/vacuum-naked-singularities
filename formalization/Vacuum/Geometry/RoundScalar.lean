module

public import Vacuum.Geometry.RoundCodazzi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For the spin-zero scalar the angular raising and lowering directions
have the same integrated norm. Real and imaginary parts split exactly.
This is the orthogonality step used for the trace and twist in (G13).
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex MeasureTheory Filter
open scoped ComplexConjugate

def realEnergy (g : Point → ℝ) :=
  ∫ z, (D (dir 0) g z)^2 + (D (dir 1) g z)^2

def starField (f : Section) (z : Point) := conj (f z)

variable {f : Section} {B : ℝ} {z : Point}

@[simp] theorem cov_zero (f : Section) (z : Point) (i : Fin 2) :
    cov 0 i f z = D (dir i) f z := by simp [cov,twist]

theorem d_star (h : DifferentiableAt ℝ f z) (i : Fin 2) :
    D (dir i) (starField f) z = conj (D (dir i) f z) :=
  DFunLike.congr_fun (conjCLE.hasFDerivAt.comp z h.hasFDerivAt).fderiv _

theorem Bounded.star (h : Bounded 0 f B) : Bounded 0 (starField f) B := by
  refine ⟨fun z => conjCLE.contDiff.contDiffAt.comp z (h.regular z),?_,?_⟩
  · intro z
    rw [starField,norm_conj]
    exact h.value z
  · intro i z
    rw [cov_zero,d_star ((h.regular z).differentiableAt (by simp)),norm_conj,← cov_zero]
    exact h.derivative _ _

theorem energy_star (h : admissible 0 f) : energy 0 (starField f) = energy 0 f := by
  obtain ⟨B,h⟩ := h
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp [gradient,d_star ((h.regular z).differentiableAt (by simp))]

theorem density_raise (h : DifferentiableAt ℝ f z) :
    density (raiseScalar f) z = density (lower 0 (starField f)) z := by
  have he : conj (raiseScalar f z) = lower 0 (starField f) z := by
    simp [lower,raiseScalar,d_star h,sub_eq_add_neg]
  rw [density,density,← he,normSq_conj]

theorem Bounded.raise_integrable (h : Bounded 0 f B) :
    Integrable (density (raiseScalar f)) volume :=
  h.star.lower_integrable.congr (Eventually.of_forall fun z =>
    (density_raise ((h.regular z).differentiableAt (by simp))).symm)

theorem raise_hodge (h : admissible 0 f) : mass (raiseScalar f) = energy 0 f := by
  obtain ⟨B,h⟩ := h
  rw [← energy_star ⟨B,h⟩,← gradient_hodge ⟨B,h.star⟩]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    density_raise ((h.regular z).differentiableAt (by simp)))

theorem split_gradient (h : DifferentiableAt ℝ f z) :
    gradient 0 f z =
      ((D (dir 0) (fun y => (f y).re) z)^2 + (D (dir 1) (fun y => (f y).re) z)^2) +
      ((D (dir 0) (fun y => (f y).im) z)^2 + (D (dir 1) (fun y => (f y).im) z)^2) := by
  have hr (i : Fin 2) : D (dir i) (fun y => (f y).re) z = (D (dir i) f z).re :=
    DFunLike.congr_fun (reCLM.hasFDerivAt.comp z h.hasFDerivAt).fderiv _
  have hi (i : Fin 2) : D (dir i) (fun y => (f y).im) z = (D (dir i) f z).im :=
    DFunLike.congr_fun (imCLM.hasFDerivAt.comp z h.hasFDerivAt).fderiv _
  simp only [gradient,cov_zero,hr,hi,normSq_apply]
  ring

theorem split_energy (h : admissible 0 f) :
    energy 0 f = realEnergy (fun y => (f y).re) + realEnergy (fun y => (f y).im) := by
  obtain ⟨B,h⟩ := h
  let P := fun (g : Point → ℝ) z => (D (dir 0) g z)^2 + (D (dir 1) g z)^2
  have hm (g : Point → ℝ) (hg : ∀ z, ContDiffAt ℝ 2 g z) : Continuous (P g) := by
    have hh (i : Fin 2) : Continuous (D (dir i) g) := continuous_iff_continuousAt.mpr
      fun z => (D_diff _ (hg z)).continuousAt
    exact ((hh 0).pow 2).add ((hh 1).pow 2)
  have hp (g : Point → ℝ) (z : Point) : 0 ≤ P g z :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  let r := fun z => (f z).re
  let t := fun z => (f z).im
  have he (z : Point) : gradient 0 f z = P r z + P t z :=
    split_gradient ((h.regular z).differentiableAt (by simp))
  have hr := hm r (fun z => reCLM.contDiff.contDiffAt.comp z (h.regular z))
  have ht := hm t (fun z => imCLM.contDiff.contDiffAt.comp z (h.regular z))
  have ha := h.gradient_integrable.mono' hr.aestronglyMeasurable (Eventually.of_forall
    fun z => (Real.norm_of_nonneg (hp r z)).trans_le
      ((le_add_of_nonneg_right (hp t z)).trans_eq (he z).symm))
  have hb := h.gradient_integrable.mono' ht.aestronglyMeasurable (Eventually.of_forall
    fun z => (Real.norm_of_nonneg (hp t z)).trans_le
      ((le_add_of_nonneg_left (hp r z)).trans_eq (he z).symm))
  exact (integral_congr_ae (Eventually.of_forall he)).trans (integral_add ha hb)

end Vacuum.Geometry.Spin.Spherical.Round
