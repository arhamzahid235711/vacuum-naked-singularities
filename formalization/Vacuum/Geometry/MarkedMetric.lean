module

public import Vacuum.Geometry.DirectionMetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Recovery of the physical cut metric from marked conformal data. The
parameter domain can have an angle-dependent upper end. Only the open
regular cone is compared, with a common normalized sky at the missing
tip. The Raychaudhuri equations are the conclusions of geometric optics.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set Filter
open scoped Topology

theorem constant_from_tip {f : ℝ → ℝ} {t b : ℝ} (ht : 0 < t)
    (hf : ∀ s ∈ Ioc 0 t, HasDerivAt f 0 s)
    (hb : Tendsto f (𝓝[>] 0) (𝓝 b)) : f t = b := by
  have he : f =ᶠ[𝓝[>] 0] fun _ => f t := by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    have hc : ContinuousOn f (Icc s t) := fun x hx =>
      (hf x ⟨hs.1.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt
    obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hs.2 hc
      (fun x hx => hf x ⟨hs.1.trans hx.1,hx.2.le⟩)
    exact (sub_eq_zero.mp
      ((div_eq_zero_iff.mp hx.symm).resolve_right (sub_pos.mpr hs.2).ne')).symm
  exact tendsto_nhds_unique tendsto_const_nhds (hb.congr' he)

/-- Wronskian uniqueness for the same scalar focusing equation. No
integrability hypothesis is needed at zero when the slopes have limits. -/
theorem focusing_unique {f g q : ℝ → ℝ} {t b : ℝ} (ht : 0 < t) (hb : b ≠ 0)
    (hp : ∀ s ∈ Ioc 0 t, g s ≠ 0)
    (hf : ∀ s ∈ Ioc 0 t, HasDerivAt f (deriv f s) s ∧
      HasDerivAt (deriv f) (q s * f s) s)
    (hg : ∀ s ∈ Ioc 0 t, HasDerivAt g (deriv g s) s ∧
      HasDerivAt (deriv g) (q s * g s) s)
    (h₁ : Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 b))
    (h₂ : Tendsto (fun s => g s / s) (𝓝[>] 0) (𝓝 b))
    (h₃ : Tendsto (deriv f) (𝓝[>] 0) (𝓝 b))
    (h₄ : Tendsto (deriv g) (𝓝[>] 0) (𝓝 b)) : f t = g t := by
  let W := fun s => deriv f s * g s - f s * deriv g s
  have hW (s : ℝ) (hs : s ∈ Ioc 0 t) : HasDerivAt W 0 s := by
    have a := hf s hs
    have b := hg s hs
    convert (a.2.fun_mul b.1).fun_sub (a.1.fun_mul b.2) using 1
    ring
  have h0 {u : ℝ → ℝ} (hu : Tendsto (fun s => u s / s) (𝓝[>] 0) (𝓝 b)) :
      Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have h := hu.mul (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    exact div_mul_cancel₀ _ (show 0 < s from hs).ne'
  have hw0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul,sub_zero] using (h₃.mul (h0 h₂)).sub ((h0 h₁).mul h₄)
  have hz (s : ℝ) (hs : s ∈ Ioc 0 t) : W s = 0 :=
    constant_from_tip hs.1 (fun x hx => hW x ⟨hx.1,hx.2.trans hs.2⟩) hw0
  have hd (s : ℝ) (hs : s ∈ Ioc 0 t) : HasDerivAt (fun r => f r / g r) 0 s := by
    have e := (hf s hs).1.fun_div (hg s hs).1 (hp s hs)
    change HasDerivAt _ (W s / g s ^ 2) s at e
    rw [hz s hs,zero_div] at e
    exact e
  have hr := h₁.div h₂ hb
  rw [div_self hb] at hr
  have he : f t / g t = 1 := by
    apply constant_from_tip ht hd
    apply hr.congr'
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    exact div_div_div_cancel_right₀ (show 0 < s from hs).ne' _ _
  exact (div_eq_one_iff_eq (hp t (right_mem_Ioc.mpr ht))).mp he

namespace Launch

/-- Agreement on an open portion of the positive cone. Every compared
point comes with its whole preceding positive half-ray. The coordinate
sky need not be orthonormal in the chosen fixed basis. -/
structure MarkedAgreement {M M' : Lorentz} (C : Launch M) (C' : Launch M')
    (a : Fin 2 → Label) (U : Set Pars) : Prop where
  vac : M.IsVacuum
  vac' : M'.IsVacuum
  open_set : IsOpen U
  radial_down : ∀ p ∈ U, ∀ s ∈ Ioc 0 p.1, (s,p.2) ∈ U
  left : ∀ p ∈ U, C.RegularCut a p
  right : ∀ p ∈ U, C'.RegularCut a p
  immersed : ∀ p ∈ U, 0 < (C.directionMetric a p.2).det
  sky : ∀ p ∈ U, C.sky p.2 = C'.sky p.2
  conformal_eq : ∀ p ∈ U, conformal (C.gamma a p) = conformal (C'.gamma a p)

namespace MarkedAgreement

variable {M M' : Lorentz} {C : Launch M} {C' : Launch M'}
    {a : Fin 2 → Label} {U : Set Pars} {p : Pars} {t : ℝ} {y : Label}
    (e : MarkedAgreement C C' a U)
include e

theorem direction_eq (hp : p ∈ U) :
    C.directionMetric a p.2 = C'.directionMetric a p.2 := by
  have h : C.sky =ᶠ[𝓝 p.2] C'.sky :=
    ((slice_diff p.1 p.2).continuousAt.eventually
      (e.open_set.eventually_mem (show slice p.1 p.2 ∈ U from hp))).mono
        fun z hz => e.sky (slice p.1 z) hz
  exact Matrix.ext fun i j => by
    rw [directionMetric, directionMetric, D_congr h (a i), D_congr h (a j)]

theorem shear_eq (hp : (t,y) ∈ U) :
    cutShear (C.metric a y) t = cutShear (C'.metric a y) t := by
  have h : conformal ∘ C.metric a y =ᶠ[𝓝 t] conformal ∘ C'.metric a y :=
    ((ray_deriv y t).continuousAt.eventually
      (e.open_set.eventually_mem (show ray y t ∈ U from hp))).mono
        fun s hs => e.conformal_eq (ray y s) hs
  have hd : sdiff (conformal ∘ C.metric a y) t = sdiff (conformal ∘ C'.metric a y) t :=
    Matrix.ext fun i j => Filter.EventuallyEq.deriv_eq
      (h.mono fun _ hq => congrFun (congrFun hq i) j)
  rw [cutShear, cutShear, hd]
  exact congrArg (fun g => shear g _) (e.conformal_eq (t,y) hp)

theorem area_eq (hp : (t,y) ∈ U) :
    area (C.gamma a (t,y)) = area (C'.gamma a (t,y)) := by
  have hq : 0 < (C.directionMetric a y).det := e.immersed (t,y) hp
  have he : C.directionMetric a y = C'.directionMetric a y := e.direction_eq (p := (t,y)) hp
  have hq' : 0 < (C'.directionMetric a y).det := he ▸ hq
  have h := e.left _ hp
  have h' := e.right _ hp
  let S := cutShear (C.metric a y)
  let q := fun s => -(1/2:ℝ) * (S s * S s).trace
  refine focusing_unique (f := area ∘ C.metric a y) (g := area ∘ C'.metric a y)
    (q := q) h.1.1 (area_pos hq).ne' ?_ ?_ ?_ (C.area_ratio_sky a h.2.1) ?_
    (C.slope_limit_sky h.2.1 hq) ?_
  · intro s hs
    exact (area_pos (e.right (s,y) (e.radial_down (t,y) hp s hs)).2.2).ne'
  · intro s hs
    have r := e.left (s,y) (e.radial_down (t,y) hp s hs)
    exact ⟨(area_rate (r.cut.metric_deriv (ray_deriv y s)) r.2.2).differentiableAt.hasDerivAt,
      (C.optical_equations e.vac r.1 r.2.1 r.2.2).1⟩
  · intro s hs
    have hq : (s,y) ∈ U := e.radial_down (t,y) hp s hs
    have r := e.right _ hq
    unfold q S
    rw [e.shear_eq hq]
    exact ⟨(area_rate (r.cut.metric_deriv (ray_deriv y s)) r.2.2).differentiableAt.hasDerivAt,
      (C'.optical_equations e.vac' r.1 r.2.1 r.2.2).1⟩
  · rw [he]
    exact C'.area_ratio_sky a h'.2.1
  · rw [he]
    exact C'.slope_limit_sky h'.2.1 hq'

theorem gamma_eq (hp : p ∈ U) : C.gamma a p = C'.gamma a p := by
  obtain ⟨t,y⟩ := p
  rw [← area_conformal (e.left _ hp).2.2, e.area_eq hp, e.conformal_eq _ hp,
    area_conformal (e.right _ hp).2.2]

theorem direct_eq (hp : p ∈ U) : C.direct a p = C'.direct a p := by
  ext i j
  rw [(e.left _ hp).direct_eq, (e.right _ hp).direct_eq]
  have h : (fun q => C.gamma a q i j) =ᶠ[𝓝 p] fun q => C'.gamma a q i j :=
    (e.open_set.eventually_mem hp).mono fun _ hq => congrFun (congrFun (e.gamma_eq hq) i) j
  rw [D_congr h]

theorem expansion_eq (hp : p ∈ U) : C.expansion a p = C'.expansion a p := by
  rw [expansion, expansion, e.gamma_eq hp, e.direct_eq hp]

end MarkedAgreement
end Launch
end Vacuum.Geometry
