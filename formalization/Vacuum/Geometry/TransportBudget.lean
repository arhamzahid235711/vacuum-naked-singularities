module

public import Vacuum.Geometry.TiltForces
public import Vacuum.Geometry.IncomingRecovery
public import Vacuum.Geometry.CrossInitial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Input for transporting the subtracted incoming trace, its angular
gradient, the frame boost and angular drift. There are no improved
bounds on those unknowns. A higher qualitative regularity reserve on
the compact repaired tile is used to apply ordinary calculus. The
numerical bounds still use only n conormal derivatives, plus one
angular derivative on the tilt and incoming shapes.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory Filter

structure StepBudget (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (S : Set Vec) (e B : ℝ) : Prop extends RayBudget n M E S e B where
  higher : ∀ x ∈ S, Reserve M E (n+1) x
  tilt_reserve : ∀ x ∈ S, TiltFrame (n+1) f z x
  low_tilt : ∀ᵐ x ∂volume.restrict S, tiltSize (low n) f z x ≤ B^2
  tilt : (∫ x in S, tiltSize n f z x) ≤ B^2
  angular : (∫ x in S, incomingAngular n M E x) ≤ B^2

variable {M : Lorentz} {E : Tetrad} {S : Set Vec} {f : Vec → ℝ} {z : Slopes} {n : ℕ}
  {e B : ℝ} {G : Vec → ℝ} {x : Vec}

def transportEnvelope (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (G : Vec → ℝ) (B : ℝ) (x : Vec) :=
  curvatureSum n (W M E) x + 4*B^2 * (G x * kernel (x 0)) +
    B^2 * incomingAngular n M E x + B^2 * tiltSize n f z x

theorem transport_majorized (hr : ClassicalAt M E n x)
    (hl : geometrySum (low n) M E x ≤ B^2) (hh : geometrySum n M E x ≤ G x)
    (ht : tiltSize (low n) f z x ≤ B^2) :
    transportSize n M E f z x ≤ transportEnvelope n M E f z G B x := by
  have hm := mul_le_mul hh hl (geometrySum_nonneg ..) ((geometrySum_nonneg ..).trans hh)
  have hq := mul_le_mul hr.annulus.kernel_le hm
    (mul_nonneg (geometrySum_nonneg ..) (geometrySum_nonneg ..))
    (mul_nonneg (by norm_num) (kernel_nonneg _))
  apply add_le_add (add_le_add (add_le_add le_rfl _) _) _
  · exact (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · rw [mul_comm (B^2)]
    exact mul_le_mul_of_nonneg_left hl (incomingAngular_nonneg ..)
  · rw [mul_comm (B^2)]
    exact mul_le_mul_of_nonneg_left ht (tiltSize_nonneg ..)

namespace StepBudget

variable (h : StepBudget n M E f z S e B)
include h

theorem tilted (x : Vec) (hx : x ∈ S) : TiltFrame n f z x :=
  ⟨(h.tilt_reserve x hx).shift.of_le (Nat.cast_le.mpr (Nat.le_succ _)),
    (h.tilt_reserve x hx).slope_reg.of_le (Nat.cast_le.mpr (Nat.le_succ _)),(h.tilt_reserve x hx).steady⟩

theorem ray {F : Scalar} (hh : ∀ x ∈ S, ContDiffAt ℝ (↑(n+1:ℕ)) F x) : RayDomain n S F :=
  ⟨h.compact,(h.domain .Bm).patch_mem,(h.domain .Bm).annulus,hh⟩

theorem boost_domain : RayDomain n S (deltaBoost M E f z) :=
  h.ray fun x hx => (h.tilt_reserve x hx).delta_boost (h.chart x hx).optical (h.higher x hx)

theorem drift_domain : RayDomain n S (deltaCoord E f z 0) :=
  h.ray fun x hx => (h.tilt_reserve x hx).delta_drift (h.higher x hx)

theorem trace_domain : RayDomain n S (deltaTrace M E f) :=
  h.ray fun x hx => (h.tilted x hx).delta_scalar (h.chart x hx).optical (h.reserve hx)

theorem angle_domain (i : Slot) : RayDomain n S (du i (deltaTrace M E f)) :=
  h.ray fun x hx => du_reg ((h.tilt_reserve x hx).delta_scalar (h.chart x hx).optical (h.higher x hx)) i

theorem tilt_finite : IntegrableOn (tiltSize n f z) S :=
  ContinuousOn.integrableOn_compact h.compact
    (fun x hx => (h.tilted x hx).continuous.continuousWithinAt)

theorem angular_finite : IntegrableOn (incomingAngular n M E) S :=
  ContinuousOn.integrableOn_compact h.compact
    (fun _ hx => (angular_incoming_cont (h.reserve hx)).continuousWithinAt)

theorem envelope (hg : MixedHigh G (B^2)) :
    IntegrableOn (transportEnvelope n M E f z G B) S ∧
    (∫ x in S, transportEnvelope n M E f z G B x) ≤ e^2 + (2+4*kernelMass)*B^4 := by
  obtain ⟨hk,hr⟩ := hg.kernel S
  have hq := hk.const_mul (4*B^2)
  have ha := h.angular_finite.const_mul (B^2)
  have ht := h.tilt_finite.const_mul (B^2)
  have h₁ := h.curvature.fun_add hq
  have h₂ := h₁.fun_add ha
  refine ⟨h₂.fun_add ht,?_⟩
  unfold transportEnvelope
  rw [integral_add h₂ ht,integral_add h₁ ha,integral_add h.curvature hq,
    integral_const_mul,integral_const_mul,integral_const_mul]
  exact (add_le_add (add_le_add (add_le_add h.curvature_le
    (mul_le_mul_of_nonneg_left hr (by positivity))) (mul_le_mul_of_nonneg_left h.angular
      (sq_nonneg _))) (mul_le_mul_of_nonneg_left h.tilt (sq_nonneg _))).trans_eq (by ring)

end StepBudget
end Vacuum.Geometry.Spin.Spherical.Round
