module

public import Vacuum.Geometry.RoundGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Global round Hodge identities, including the trace-free divergence
and the separation of the two scalar gradients. The spin field is
specified on a single stereographic plane. The regularity inputs at
the omitted point are qualitative bounds only on the field and its
round covariant first derivatives.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Complex

def mass (f : Section) := ∫ z, density f z

def energy (m : ℝ) (f : Section) := ∫ z, gradient m f z

def admissible (m : ℝ) (f : Section) : Prop := ∃ B, Bounded m f B

theorem mass_nonneg (f : Section) : 0 ≤ mass f :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _)

theorem energy_nonneg (m : ℝ) (f : Section) : 0 ≤ energy m f :=
  integral_nonneg fun _ => add_nonneg (normSq_nonneg _) (normSq_nonneg _)

variable {m B : ℝ} {f : Section}

theorem Bounded.div_integrable (h : Bounded m f B) :
    Integrable (div (current m f)) volume := by
  apply ((h.lower_integrable.sub h.gradient_integrable).sub (h.integrable.const_mul m)).congr
  exact Eventually.of_forall fun z => (local_hodge m (h.regular z)).symm

theorem hodge (h : admissible m f) :
    mass (lower m f) = energy m f + m * mass f := by
  obtain ⟨B,h⟩ := h
  have he := boundary_vanishes (sq_nonneg B) h.current_bound
    (fun z => current_diff m (h.regular z)) h.div_integrable
  have hh : div (current m f) = fun z =>
      density (lower m f) z - gradient m f z - m * density f z :=
    funext fun z => local_hodge m (h.regular z)
  have hi : Integrable (fun z => density (lower m f) z - gradient m f z) volume :=
    h.lower_integrable.sub h.gradient_integrable
  rw [hh,integral_sub hi (h.integrable.const_mul m),
    integral_sub h.lower_integrable h.gradient_integrable,integral_const_mul] at he
  unfold mass energy
  linarith only [he]

/-- For components a,b of a trace-free symmetric tensor the full squared
norm is twice the squared norm of the complex section a + i b. -/
theorem tensor_hodge (h : admissible 2 f) :
    2 * mass (lower 2 f) = 2 * energy 2 f + 2 * (2 * mass f) := by
  rw [hodge h]
  ring

theorem gradient_hodge (h : admissible 0 f) : mass (lower 0 f) = energy 0 f := by
  rw [hodge h,zero_mul,add_zero]

theorem shear_coercive (h : admissible 2 f) :
    energy 2 f + mass f ≤ mass (lower 2 f) := by
  rw [hodge h]
  linarith only [mass_nonneg f]

theorem coercive_unique (h : admissible 2 f) (hu : ∀ z, lower 2 f z = 0) :
    f = fun _ => 0 := by
  have he := hodge h
  have hm : mass (lower 2 f) = 0 := by simp [mass,density,hu]
  have hz : mass f = 0 := by linarith only [he,hm,mass_nonneg f,energy_nonneg 2 f]
  obtain ⟨B,hf⟩ := h
  have ha : density f =ᵐ[volume] fun _ => 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _)) hf.integrable).mp hz
  have hs : Continuous scale := continuous_iff_continuousAt.mpr fun _ =>
    (scale_reg _ 0).continuousAt
  have hd : Continuous (density f) :=
    (hs.pow 2).mul (continuous_normSq.comp hf.continuous)
  have ht := Measure.eq_of_ae_eq ha hd continuous_const
  funext z
  have hh := congrFun ht z
  exact normSq_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (scale_pos z).ne'))

end Vacuum.Geometry.Spin.Spherical.Round
