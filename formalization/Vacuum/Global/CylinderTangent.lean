module

public import Vacuum.Global.CylinderAtlas
public import Vacuum.Global.TimeEndpoint

/-!
# Arbitrary causal velocities in the positive cylinder

The parameter need not be the cylinder time. The coordinate derivative
is a nonnegative multiple of a velocity in the causal disk. Vanishing
derivative is allowed. The chart may depend on the point of the curve.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace Vacuum.Global.Cylinder.Reduced
variable {W : Type*} [MetricSpace W] (R : Reduced W)

/-- Pointwise coordinate data for a tangent. The last two bounds are
on the smooth chart and its normalized velocity disk, independent of
the scaling of this tangent. -/
structure Tangent (γ : ℝ → ℝ × W) (t B M : ℝ) where
  e : R.TimeChart (γ t) B
  u : ℝ → R4
  origin : u t = 0
  chart : γ =ᶠ[𝓝 t] e.Φ ∘ u
  v : R4
  disk : v ∈ speedDisk e.g
  k : ℝ
  nonneg : 0 ≤ k
  derivative : HasDerivAt u (k • v) t
  speed : ∀ a ∈ speedDisk e.g, ‖a‖ ≤ M
  regular : ∀ᶠ x in 𝓝 (0 : R4), dist (e.Φ x) (γ t) ≤ M * ‖x‖

namespace Tangent
variable {R} {γ : ℝ → ℝ × W} {t B M S C : ℝ} {G : Set (ℝ × W)}
    (h : R.Tangent γ t B M)

theorem scalar {f : ℝ × W → ℝ} {L : R4 →L[ℝ] ℝ}
    (hf : HasFDerivAt (f ∘ h.e.Φ) L 0) :
    HasDerivAt (f ∘ γ) (h.k * L h.v) t := by
  rw [← h.origin] at hf
  have he := hf.comp_hasDerivAt t h.derivative
  rw [map_smul,smul_eq_mul] at he
  exact he.congr_of_eventuallyEq (h.chart.fun_comp _)

theorem clock : deriv (Prod.fst ∘ γ) t = h.k := by
  rw [(h.scalar h.e.time).deriv]
  change h.k * h.v 0 = _
  rw [h.disk.1,mul_one]

include h in
theorem distance_bound (hM : 0 ≤ M) (a : ℝ × W) :
    deriv (fun s => dist (γ s) a) t ≤ (M*M) * deriv (Prod.fst ∘ γ) t := by
  have hv : ∀ᶠ s in 𝓝 t, dist (γ s) (γ t) ≤ M*‖h.u s - h.u t‖ := by
    have ht := h.derivative.continuousAt.tendsto
    rw [h.origin] at ht
    filter_upwards [h.chart,ht.eventually h.regular] with s hs he
    rw [hs,h.origin,sub_zero]
    exact he
  refine (deriv_le_in_chart a h.derivative hv).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.nonneg,h.clock]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.speed _ h.disk) h.nonneg) hM).trans_eq (by ring)

include h in
theorem weight_bound (H : R.LocalComparison G) (hp : γ t ∈ R.future)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (hs : R.s (γ t) ≤ S) (hC : S/R.d*B < C) :
    deriv (weight C R.Θ ∘ γ) t ≤ 0 := by
  have hd := (weight_derivative (C := C) h.e.time h.e.factor).differentiableAt.hasFDerivAt
  rw [(h.scalar hd).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos h.nonneg
    (h.e.strict (H.history_pos hp.1) hp.1.1 hp.1.2 hB hS hs hC h.disk).le

end Tangent
end Vacuum.Global.Cylinder.Reduced
