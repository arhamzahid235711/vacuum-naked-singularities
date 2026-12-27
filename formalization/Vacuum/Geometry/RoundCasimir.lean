module

public import Vacuum.Geometry.RoundHierarchy
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The three rotation derivatives represent an entire extra ordinary
angular derivative. Their total squared norm is the round covariant
gradient square plus m² times the section square. This computes the
Casimir directly in the chart, without a branch choice for a spin
bundle or a spherical harmonic expansion.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex Filter MeasureTheory

def basis : Fin 3 → Direction := ![⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩]

theorem real_frame (z : Point) (a b c : ℝ) :
    (∑ i, (X (basis i) z * a + Y (basis i) z * b + phase (basis i) z * c)^2) =
      (weight z * a + z 1 * c)^2 + (weight z * b - z 0 * c)^2 + c^2 := by
  simp [Fin.sum_univ_succ,basis,X,Y,weight,phase]
  ring

theorem complex_frame (z : Point) (a b c : ℂ) :
    (∑ i, normSq (X (basis i) z * a + Y (basis i) z * b + phase (basis i) z * c)) =
      normSq (weight z * a + z 1 * c) + normSq (weight z * b - z 0 * c) + normSq c := by
  simp [normSq_apply,← sq,Finset.sum_add_distrib,real_frame]
  ring

theorem casimir (m : ℝ) (f : Section) (z : Point) :
    (∑ i, normSq (lie (basis i) m f z)) = weight z ^ 2 * gradient m f z + m^2*normSq (f z) := by
  have he (i : Fin 3) : lie (basis i) m f z =
      X (basis i) z * D (dir 0) f z + Y (basis i) z * D (dir 1) f z +
      phase (basis i) z * (m * I * f z) := by unfold lie; ring
  have hu : (weight z:ℂ) * ↑(scale z) = 1 := by rw [← ofReal_mul,weight_scale,ofReal_one]
  have h₀ : weight z * D (dir 0) f z + z 1 * (m * I * f z) =
      ↑(weight z) * cov m 0 f z := by
    simp [cov,twist,rotation]
    linear_combination -(z 1 : ℂ) * m * I * f z * hu
  have h₁ : weight z * D (dir 1) f z - z 0 * (m * I * f z) =
      ↑(weight z) * cov m 1 f z := by
    simp [cov,twist,rotation]
    linear_combination (z 0 : ℂ) * m * I * f z * hu
  simp only [he,complex_frame,h₀,h₁,normSq_mul,normSq_ofReal,normSq_I,gradient]
  ring

theorem weighted_casimir (m : ℝ) (f : Section) (z : Point) :
    (∑ i, density (lie (basis i) m f) z) = gradient m f z + m^2*density f z := by
  simp only [density,← Finset.mul_sum,casimir,mul_add,← mul_assoc,← mul_pow,scale_weight]
  ring

variable {f : Section} {B m : ℝ}

theorem Bounded.rotation_integrable (h : Bounded m f B) (i : Fin 3) :
    Integrable (density (lie (basis i) m f)) volume := by
  have hl : Continuous (lie (basis i) m f) :=
    continuous_iff_continuousAt.mpr fun z => (lie_regular _ _ (n:=1)
      (show ContDiffAt ℝ (1+1) f z by norm_num; exact h.regular z)).continuousAt
  have hs : Continuous scale := continuous_iff_continuousAt.mpr fun _ =>
    (scale_reg _ 0).continuousAt
  have hd : Continuous (density (lie (basis i) m f)) :=
    (hs.pow 2).mul (continuous_normSq.comp hl)
  apply (h.gradient_integrable.add (h.integrable.const_mul (m^2))).mono' hd.aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (density_nonneg ..)]
  change _ ≤ gradient m f z + m^2*density f z
  rw [← weighted_casimir]
  exact Finset.single_le_sum (f:=fun j => density (lie (basis j) m f) z)
    (fun _ _ => density_nonneg ..) (Finset.mem_univ _)

theorem rotation_sum (h : admissible m f) :
    (∑ i, mass (lie (basis i) m f)) = energy m f + m^2*mass f := by
  obtain ⟨B,h⟩ := h
  simp only [mass,energy,← integral_finsetSum Finset.univ (fun i _ => h.rotation_integrable i),
    weighted_casimir,integral_add h.gradient_integrable (h.integrable.const_mul (m^2)),
    integral_const_mul]

end Vacuum.Geometry.Spin.Spherical.Round
