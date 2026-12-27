module

public import Vacuum.Geometry.Area
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
From the two covariant Sachs transport equations to the actual area and
shear derivatives, without presupposing an equation for the determinant.
The local covariant equations are proved for affine variations in Congruence.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter
open scoped Topology

/-- The mixed shape endomorphism along a generator. -/
def optical (G H : ℝ → Screen) (s : ℝ) : Screen := mixed (G s) (H s)

/-- The curvature observable defined intrinsically by the marked cut metric. -/
def markedCurvature (G : ℝ → Screen) (s : ℝ) : Screen :=
  -sdiff (cutShear G) s -
    (2 * (deriv (area ∘ G) s / area (G s))) • cutShear G s

/-- Covariant transport in commuting angular labels at a regular point. -/
structure SachsAt (G H : ℝ → Screen) (A : Screen) (s : ℝ) : Prop where
  pos : 0 < (G s).det
  metric : ∀ᶠ t in 𝓝 s, HasScreenDerivAt G ((2 : ℝ) • H t) t
  form : HasScreenDerivAt H (H s * optical G H s - A) s

namespace SachsAt

variable {G H : ℝ → Screen} {A : Screen} {s : ℝ} (h : SachsAt G H A s)
include h

theorem here : HasScreenDerivAt G ((2 : ℝ) • H s) s := h.metric.self_of_nhds

theorem pos_near : ∀ᶠ t in 𝓝 s, 0 < (G t).det :=
  continuousAt_const.eventually_lt h.here.det.continuousAt h.pos

theorem area_deriv : HasDerivAt (area ∘ G) (rate (optical G H s) * area (G s)) s :=
  area_rate h.here h.pos

theorem log_area : deriv (area ∘ G) s / area (G s) = rate (optical G H s) := by
  rw [h.area_deriv.deriv, mul_div_cancel_right₀ _ (area_pos h.pos).ne']

theorem shear_eq : cutShear G s = tf (optical G H s) :=
  cutShear_eq h.here h.pos

theorem trace_zero : (cutShear G s).trace = 0 := by rw [h.shear_eq, trace_tf]

/-- Raising one index reverses the sign of the quadratic term. -/
theorem riccati : HasScreenDerivAt (optical G H)
    (-(optical G H s * optical G H s) - tidal (G s) A) s := by
  have dh := h.here.inv_mul h.form h.pos.ne'
  have alg : H s * optical G H s - A - (2:ℝ) • H s * optical G H s =
      -(H s * optical G H s) - A := by
    rw [Matrix.smul_mul, two_smul]
    abel
  change HasScreenDerivAt (optical G H)
    ((G s)⁻¹ * (H s * optical G H s - A - (2:ℝ) • H s * optical G H s)) s at dh
  rw [alg, mul_sub, mul_neg, ← mul_assoc] at dh
  exact dh

theorem rate_deriv : HasDerivAt (fun t => rate (optical G H t))
    (-(rate (cutShear G s * cutShear G s) + rate (optical G H s) ^ 2) -
      rate (tidal (G s) A)) s := by
  have hd := h.riccati.trace.div_const 2
  rw [Matrix.trace_sub, Matrix.trace_neg, sub_div, neg_div] at hd
  rw [h.shear_eq, ← rate_sq]
  exact hd

/-- Raychaudhuri before imposing the vacuum equations. -/
theorem raychaudhuri :
    HasDerivAt (deriv (area ∘ G))
      (-(rate (cutShear G s * cutShear G s) + rate (tidal (G s) A)) * area (G s)) s := by
  have he : deriv (area ∘ G) =ᶠ[𝓝 s] fun t => rate (optical G H t) * area (G t) := by
    filter_upwards [h.metric, h.pos_near] with t ht hp
    exact (area_rate ht hp).deriv
  have hd := h.rate_deriv.fun_mul h.area_deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1 <;> try rfl
  simp only [Function.comp_apply]
  ring

theorem shear_deriv : HasScreenDerivAt (cutShear G)
    (-(tf (tidal (G s) A)) - (2 * rate (optical G H s)) • cutShear G s) s := by
  have he : cutShear G =ᶠ[𝓝 s] fun t => tf (optical G H t) := by
    filter_upwards [h.metric, h.pos_near] with t ht hp
    exact cutShear_eq ht hp
  have hd := h.riccati.sub (HasScreenDerivAt.smul_const 1 (h.riccati.trace.div_const 2))
  change HasScreenDerivAt (fun t => tf (optical G H t))
    (tf (-(optical G H s * optical G H s) - tidal (G s) A)) s at hd
  rw [tf_sub, tf_neg, tf_mul_self, ← h.shear_eq] at hd
  rw [show -tf (tidal (G s) A) - (2 * rate (optical G H s)) • cutShear G s =
      -((2 * rate (optical G H s)) • cutShear G s) - tf (tidal (G s) A) by abel]
  exact hd.congr he

/-- The marked curvature equals the trace-free part of the raised angular block. -/
theorem curvature_eq_tf : markedCurvature G s = tf (tidal (G s) A) := by
  rw [markedCurvature, h.log_area, h.shear_deriv.sdiff_eq]
  abel

theorem vacuum_area (hv : (tidal (G s) A).trace = 0) :
    HasDerivAt (deriv (area ∘ G))
      (-(1/2 : ℝ) * (cutShear G s * cutShear G s).trace * area (G s)) s := by
  convert h.raychaudhuri using 1
  unfold rate
  rw [hv]
  ring

theorem vacuum_curvature (hv : (tidal (G s) A).trace = 0) :
    markedCurvature G s = tidal (G s) A := by
  rw [h.curvature_eq_tf, tf, rate, hv]
  simp

end SachsAt
end Vacuum.Geometry
