module

public import Vacuum.Geometry.ShellNorms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The nonlinear shell estimate after one arbitrary word on an actual
vacuum annulus. This is a divergence inequality: the ordinary
integrability of the divergence is explicit here. All nonlinear
source estimates are derived. The source error is quartic in the
common amplitude after using a portion of the bulk damping.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set Filter Shell Complex

variable {J : List Mode} {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {K : Set Vec}
    {D ε : ℝ} {x : Vec}

theorem wordDensity_nonneg (J : List Mode) (M : Lorentz) (E : Tetrad) (x : Vec) :
    0 ≤ wordDensity J M E x := by
  unfold wordDensity density
  have hp := Band.pow_nonneg (x 0/x 1)
  have hs := mag_nonneg (-(1/2)) x
  change 0 ≤ singular (x 0/x 1) at hs
  exact add_nonneg (add_nonneg (mul_nonneg hp (normSq_nonneg _)) (normSq_nonneg _))
    (mul_nonneg hs (add_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (normSq_nonneg _)))

theorem ClassicalAt.density_cont (h : ClassicalAt M E J.length x) :
    ContinuousAt (wordDensity J M E) x := by
  have hw (i : Fin 5) :
      ContinuousAt (fun y => normSq (curvatureWord J M E y i)) x :=
    continuous_normSq.continuousAt.comp (continuousAt_pi.mp h.curvature_diff.continuousAt i)
  have hp := (mag_reg (n:=0) (4/3) h.inside h.off).continuousAt
  have hs := (mag_reg (n:=0) (-(1/2)) h.inside h.off).continuousAt
  exact ((hp.mul (hw 0)).add (hw 1)).add (hs.mul (((hw 2).add (hw 3)).add (hw 4)))

theorem ShellNorms.density_integrable (h : ShellNorms J.length M E ν K D ε)
    (hc : IsCompact K) (hk : K ⊆ patch) : Integrable (wordDensity J M E) ν := by
  obtain ⟨G,F,_,_,ha⟩ := h.mixed
  obtain ⟨A,_,hh⟩ := curvature_estimate J hc hk
  let S := {x | ContinuousAt (wordDensity J M E) x}
  have hs : ∀ᵐ x ∂ν, x ∈ S := ha.mono fun _ hx => hx.point.density_cont
  have ht : ContinuousOn (wordDensity J M E) S := fun _ hx => hx.continuousWithinAt
  have hm := ht.aemeasurable (μ:=ν) (measurableSet_of_continuousAt _)
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hm
  apply (h.curvature.const_mul A).mono' hm.aestronglyMeasurable
  filter_upwards [h.region,ha] with x hx he
  rw [Real.norm_of_nonneg (wordDensity_nonneg ..)]
  exact hh _ _ hx (he.point.W_reg.of_le (Nat.cast_le.mpr (by omega)))
    he.point.annulus.scale he.point.annulus.band

theorem word_integral (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {ε : ℝ},
      ShellNorms J.length M E ν K D ε → ∀ C : Cutoff,
      Integrable (M.divergence (wordCurrent J C M E)) ν →
      (∫ x, M.divergence (wordCurrent J C M E) x ∂ν) +
        (C.μ/256) * (∫ x, wordDensity J M E x ∂ν) ≤ A * ε^4 := by
  obtain ⟨B,hB,hb⟩ := cutoff_bound hc hk
  obtain ⟨A,hA,ha⟩ := nonlinear_shell J hc hk
  refine ⟨A*majorantFactor B D,mul_nonneg hA (majorantFactor_nonneg B hD),?_⟩
  intro M E ν ε h C hd
  obtain ⟨G,F,hg,hf,ht⟩ := h.mixed
  obtain ⟨hi,he⟩ := h.majorant_le hD hg hf B
  have hu := h.density_integrable hc hk
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left he hA)
  rw [← integral_const_mul,← integral_add hd (hu.const_mul _),← integral_const_mul]
  apply integral_mono_ae (hd.add (hu.const_mul _)) (hi.const_mul _)
  filter_upwards [h.region,ht] with x hx hy
  obtain ⟨hm,hh,hl,hs,hp⟩ := hy.geometry h.nonneg h.small hB (hb x hx)
  exact (ha hx hy.point hm hh hl hs hp C).trans (mul_le_mul_of_nonneg_left (hy.shell B) hA)

end Vacuum.Geometry.Spin.Spherical.Calc
