module

public import Vacuum.Geometry.RecoveryInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Integrated (G14), including integrability across the signed front.
All constants are chosen before the metric, frame, measured set and
amplitude. Enlarging that amplitude by a fixed factor produces the
inputs for the physical hierarchy, now without postulating (10).
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter MeasureTheory Set Shell

variable {n : ℕ} {M : Lorentz} {E : Tetrad} {x : Vec} {K : Set Vec}
    {ν : Measure Vec} {D ε η : ℝ} {G : Vec → ℝ} {F : ℝ → ℝ → ℝ}

theorem recovered_derivative (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {ε : ℝ},
      RecoveryNorms n M E ν K D ε → ε ≤ 1 →
      Integrable (derivativeInput n M E) ν ∧
        (∫ x, derivativeInput n M E x ∂ν) ≤ A * ε^4 := by
  obtain ⟨C,hC,he⟩ := derivative_estimate n hc hk
  have hp := kernelMass_nonneg
  refine ⟨C * (2 + 2 * D * (1+4*kernelMass)),by positivity,?_⟩
  intro M E ν ε h hs
  obtain ⟨G,F,hg,hf,ha⟩ := h.mixed
  obtain ⟨hi,hh⟩ := h.majorant hD hg hf
  have ht : ∀ᵐ x ∂ν, derivativeInput n M E x ≤ C * recoveryMajorant n M E G F ε x := by
    filter_upwards [h.region,ha] with x hx hu
    have hl := hu.1.geom.trans (show ε^2 ≤ 1 by nlinarith [h.nonneg])
    exact (he ⟨M,E,x,hu.1.point,hl⟩ hx).trans
      (mul_le_mul_of_nonneg_left (hu.1.derivative_source hf hu.2) hC)
  let S := {x | ContinuousAt (derivativeInput n M E) x}
  have hv : ∀ᵐ x ∂ν, x ∈ S := ha.mono fun _ hy => hy.1.point.derivative_cont
  have hu : ContinuousOn (derivativeInput n M E) S := fun _ hy => hy.continuousWithinAt
  have hm := hu.aemeasurable (μ:=ν) (measurableSet_of_continuousAt _)
  rw [Measure.restrict_eq_self_of_ae_mem hv] at hm
  have hd : Integrable (derivativeInput n M E) ν := (hi.const_mul C).mono'
    hm.aestronglyMeasurable (ht.mono fun _ hy => by
      rw [Real.norm_of_nonneg (derivativeInput_nonneg ..)]
      exact hy)
  refine ⟨hd,(integral_mono_ae hd (hi.const_mul C) ht).trans ?_⟩
  rw [integral_const_mul,mul_assoc C]
  exact mul_le_mul_of_nonneg_left hh hC

theorem RecoveryNorms.promote (h : RecoveryNorms n M E ν K D ε)
    (he : ε ≤ η) (hs : η ≤ 1/32768)
    (hi : Integrable (derivativeInput n M E) ν)
    (hd : (∫ x, derivativeInput n M E x ∂ν) ≤ η^4) :
    ShellNorms n M E ν K D η := by
  have hp := pow_le_pow_left₀ h.nonneg he 2
  refine ⟨h.nonneg.trans he,hs,h.region,h.volume_le,h.curvature,h.curvature_le.trans hp,hi,hd,?_⟩
  obtain ⟨G,F,hg,hf,ha⟩ := h.mixed
  refine ⟨G,F,⟨hg.measurable,hg.nonneg,?_⟩,⟨hf.measurable,hf.nonneg,sq_nonneg _,?_⟩,?_⟩
  · obtain ⟨H,hH,h₁,h₂⟩ := hg.slices
    exact ⟨H,hH,h₁.trans hp,h₂⟩
  · exact hf.slices.mono fun _ hu => ⟨hu.1,hu.2.trans hp⟩
  · exact ha.mono fun _ hu => ⟨hu.1.point,hu.1.geom.trans hp,hu.1.high,hu.1.top,
      hu.1.lower.trans hp⟩

theorem recovered_shell (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {ε : ℝ},
      RecoveryNorms n M E ν K D ε → B*ε ≤ 1/32768 →
      ShellNorms n M E ν K D (B*ε) := by
  obtain ⟨A,hA,ha⟩ := recovered_derivative n hc hk hD
  have hp : 1 ≤ A+1 := by linarith
  refine ⟨A+1,hp,?_⟩
  intro M E ν ε h hs
  have hh := le_mul_of_one_le_left h.nonneg hp
  obtain ⟨hi,hd⟩ := ha h (by linarith)
  apply h.promote hh hs hi
  rw [mul_pow]
  have h₁ : A ≤ (A+1)^4 := by
    apply (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)).trans
    exact le_self_pow₀ hp (by decide)
  exact hd.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))

end Vacuum.Geometry.Spin.Spherical.Calc
