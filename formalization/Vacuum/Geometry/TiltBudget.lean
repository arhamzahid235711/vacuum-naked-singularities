module

public import Vacuum.Geometry.TiltFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The linear inputs to geometric recovery on one compact tile are
the subtracted boost and drift and the angular derivative of the
subtracted incoming trace. The angular derivatives of the physical
incoming shapes are required at the bootstrap size B only.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory Filter

structure IncomingBudget (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (S : Set Vec) (e d B : ℝ) : Prop extends RayBudget n M E S e B where
  tilted : ∀ x ∈ S, TiltFrame n f z x
  low_tilt : ∀ᵐ x ∂volume.restrict S, tiltSize (low n) f z x ≤ B^2
  tilt : (∫ x in S, tiltSize n f z x) ≤ B^2
  angular : (∫ x in S, incomingAngular n M E x) ≤ B^2
  linear : (∫ x in S, linearSize n M E f z x) ≤ d^2
  trace : (∫ x in S, angularSum n (deltaTrace M E f) x) ≤ d^2

variable {M : Lorentz} {E : Tetrad} {S : Set Vec} {f : Vec → ℝ} {z : Slopes} {n : ℕ}
  {e d B : ℝ} {G : Vec → ℝ} {x : Vec}

def sourceMajorant (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (G : Vec → ℝ) (B : ℝ) (x : Vec) :=
  curvatureSum n (W M E) x + 4*B^2 * (G x * kernel (x 0)) +
    B^2 * incomingAngular n M E x + linearSize n M E f z x + B^2 * tiltSize n f z x

theorem source_majorized (hr : ClassicalAt M E n x)
    (hl : geometrySum (low n) M E x ≤ B^2) (hh : geometrySum n M E x ≤ G x)
    (ht : tiltSize (low n) f z x ≤ B^2) :
    sourceSize n M E f z x ≤ sourceMajorant n M E f z G B x := by
  have hm := mul_le_mul hh hl (geometrySum_nonneg ..) ((geometrySum_nonneg ..).trans hh)
  have hq := mul_le_mul hr.annulus.kernel_le hm
    (mul_nonneg (geometrySum_nonneg ..) (geometrySum_nonneg ..))
    (mul_nonneg (by norm_num) (kernel_nonneg _))
  apply add_le_add (add_le_add (add_le_add (add_le_add le_rfl _) _) le_rfl) _
  · exact (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · rw [mul_comm (B^2)]
    exact mul_le_mul_of_nonneg_left hl (incomingAngular_nonneg ..)
  · rw [mul_comm (B^2)]
    exact mul_le_mul_of_nonneg_left ht (tiltSize_nonneg ..)

namespace IncomingBudget

variable (h : IncomingBudget n M E f z S e d B)
include h

theorem tilt_finite : IntegrableOn (tiltSize n f z) S :=
  ContinuousOn.integrableOn_compact h.compact
    (fun x hx => (h.tilted x hx).continuous.continuousWithinAt)

theorem angular_finite : IntegrableOn (incomingAngular n M E) S :=
  ContinuousOn.integrableOn_compact h.compact
    (fun _ hx => (angular_incoming_cont (h.reserve hx)).continuousWithinAt)

theorem linear_finite : IntegrableOn (linearSize n M E f z) S :=
  ContinuousOn.integrableOn_compact h.compact
    (fun x hx => ((h.tilted x hx).linear_cont (h.chart _ hx).optical (h.reserve hx)).continuousWithinAt)

theorem trace_finite : IntegrableOn (angularSum n (deltaTrace M E f)) S :=
  ContinuousOn.integrableOn_compact h.compact fun x hx =>
    (angular_cont ((h.tilted x hx).delta_scalar (h.chart _ hx).optical
      (h.reserve hx))).continuousWithinAt

theorem source_finite : IntegrableOn (sumSq n (deltaSource M E f)) S :=
  ContinuousOn.integrableOn_compact h.compact fun x hx =>
    ((h.tilted x hx).source_cont (h.chart _ hx).optical (h.reserve hx)
      h.vacuum).continuousWithinAt

theorem majorant (hg : MixedHigh G (B^2)) :
    IntegrableOn (sourceMajorant n M E f z G B) S ∧
    (∫ x in S, sourceMajorant n M E f z G B x) ≤ e^2 + d^2 + (2+4*kernelMass)*B^4 := by
  obtain ⟨hk,hr⟩ := hg.kernel S
  have hq := hk.const_mul (4*B^2)
  have ha := h.angular_finite.const_mul (B^2)
  have ht := h.tilt_finite.const_mul (B^2)
  have h₁ := h.curvature.fun_add hq
  have h₂ := h₁.fun_add ha
  have h₃ := h₂.fun_add h.linear_finite
  refine ⟨h₃.fun_add ht,?_⟩
  unfold sourceMajorant
  rw [integral_add h₃ ht,integral_add h₂ h.linear_finite,integral_add h₁ ha,
    integral_add h.curvature hq,integral_const_mul,integral_const_mul,integral_const_mul]
  exact (add_le_add (add_le_add (add_le_add (add_le_add h.curvature_le
    (mul_le_mul_of_nonneg_left hr (by positivity))) (mul_le_mul_of_nonneg_left h.angular
      (sq_nonneg _))) h.linear) (mul_le_mul_of_nonneg_left h.tilt (sq_nonneg _))).trans_eq (by ring)

end IncomingBudget
end Vacuum.Geometry.Spin.Spherical.Round
