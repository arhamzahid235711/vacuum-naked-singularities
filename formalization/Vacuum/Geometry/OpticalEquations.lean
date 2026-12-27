module

public import Vacuum.Geometry.Congruence
public import Vacuum.Geometry.Sachs

/-!
The optical equations of a spacetime chart. All geometric assumptions on
the congruence precede differentiating its Gram matrix. The conclusions are
derivatives in the actual affine parameter.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Lorentz

open Filter
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {M : Lorentz} {σ : P → Vec} {k : P} {a : Fin 2 → P}
    {r : ℝ → P} {s : ℝ}

theorem CutAt.metric_deriv (h : M.CutAt σ k a (r s)) (hr : HasDerivAt r k s) :
    HasScreenDerivAt (M.cut σ a ∘ r) ((2 : ℝ) • M.shape σ k a (r s)) s := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, ← h.D_cut]
  exact (h.cut_diff i j).hasFDerivAt.comp_hasDerivAt s hr

theorem CutAt.shape_deriv (h : M.CutAt σ k a (r s)) (hr : HasDerivAt r k s) :
    HasScreenDerivAt (M.shape σ k a ∘ r)
      (M.shape σ k a (r s) * ((M.cut σ a (r s))⁻¹ * M.shape σ k a (r s)) -
        M.extreme σ k a (r s)) s := by
  intro i j
  rw [← h.D_shape]
  exact (h.shape_diff i j).hasFDerivAt.comp_hasDerivAt s hr

/-- Sachs from actual geodesics and their commuting angular variations. -/
theorem sachs_of_congruence (hr : ∀ᶠ t in 𝓝 s, HasDerivAt r k t)
    (hcut : ∀ᶠ t in 𝓝 s, M.CutAt σ k a (r t)) :
    SachsAt (M.cut σ a ∘ r) (M.shape σ k a ∘ r) (M.extreme σ k a (r s)) s := by
  refine ⟨hcut.self_of_nhds.positive, ?_, hcut.self_of_nhds.shape_deriv hr.self_of_nhds⟩
  filter_upwards [hr,hcut] with t ht hc
  exact hc.metric_deriv ht

/-- The metric need not be vacuum for the Ricci form of Raychaudhuri. -/
theorem raychaudhuri_of_congruence (hr : ∀ᶠ t in 𝓝 s, HasDerivAt r k t)
    (hcut : ∀ᶠ t in 𝓝 s, M.CutAt σ k a (r t)) :
    let γ := M.cut σ a ∘ r
    let K := D k σ (r s)
    HasDerivAt (deriv (area ∘ γ))
      (-(rate (cutShear γ s * cutShear γ s) + M.ric (σ (r s)) K K / 2) * area (γ s)) s := by
  dsimp only
  rw [hcut.self_of_nhds.screen.ric_eq]
  exact (sachs_of_congruence hr hcut).raychaudhuri

/-- MS.1 away from the vertex, and the MS.6 curvature identification,
from the coordinate vacuum equations. No screen ODE is an input. -/
theorem vacuum_optics (hv : M.IsVacuum)
    (hr : ∀ᶠ t in 𝓝 s, HasDerivAt r k t)
    (hcut : ∀ᶠ t in 𝓝 s, M.CutAt σ k a (r t)) :
    let γ := M.cut σ a ∘ r
    let S := cutShear γ
    let φ := area ∘ γ
    (conformal (γ s)).det = 1 ∧
    0 < φ s ∧
    S s = tf (mixed (γ s) (M.shape σ k a (r s))) ∧
    (S s).trace = 0 ∧
    HasDerivAt (deriv φ) (-(1/2 : ℝ) * (S s * S s).trace * φ s) s ∧
    markedCurvature γ s = tidal (γ s) (M.extreme σ k a (r s)) := by
  have h := sachs_of_congruence hr hcut
  have hz := hcut.self_of_nhds.screen.tidal_trace hv
  exact ⟨det_conformal h.pos, area_pos h.pos, h.shear_eq, h.trace_zero,
    h.vacuum_area hz, h.vacuum_curvature hz⟩

/-- The lowered metric times the measured endomorphism gives the actual
curvature of the two angular variations and the affine generator. -/
theorem vacuum_tidal_slots (hv : M.IsVacuum)
    (hr : ∀ᶠ t in 𝓝 s, HasDerivAt r k t)
    (hcut : ∀ᶠ t in 𝓝 s, M.CutAt σ k a (r t)) (i j : Fin 2) :
    let γ := M.cut σ a ∘ r
    let J := variations σ a (r s)
    let K := D k σ (r s)
    (γ s * markedCurvature γ s) i j =
      M.g (σ (r s)) (M.R (σ (r s)) (J j) K K) (J i) := by
  have h := sachs_of_congruence hr hcut
  dsimp only
  rw [h.vacuum_curvature (hcut.self_of_nhds.screen.tidal_trace hv), tidal,
    Matrix.mul_nonsing_inv_cancel_left _ _ (IsUnit.mk0 _ h.pos.ne')]
  rfl

end Vacuum.Geometry.Lorentz
