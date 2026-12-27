module

public import Vacuum.Geometry.NonlinearShell
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
Fubini in the order v, u, angles for the underlying coordinate
measure. The numerical identities check which coordinate is which.
The integral bound proves integrability of the product, as opposed to
merely comparing integrals under an extra integrability hypothesis.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Filter

abbrev Angles := Fin 2 → ℝ
abbrev Slices := ℝ × ℝ × Angles

def rayMap : Vec ≃ᵐ Slices :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 1).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0))

theorem rayMap_apply (x : Vec) : rayMap x = (x 1,x 0,![x 2,x 3]) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

theorem rayMap_symm (v u : ℝ) (θ : Angles) :
    rayMap.symm (v,u,θ) = ![u,v,θ 0,θ 1] := by
  apply rayMap.injective
  rw [rayMap.apply_symm_apply,rayMap_apply]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

theorem rayMap_preserving : MeasurePreserving rayMap volume volume := by
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 1
  have hq := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  exact hp.trans (MeasurePreserving.prod (MeasurePreserving.id volume) hq)

theorem integral_prod_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} {g : α → ℝ}
    (hm : AEStronglyMeasurable f (μ.prod ν)) (hn : ∀ z, 0 ≤ f z) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν ∧ (∫ y, f (x,y) ∂ν) ≤ g x) :
    Integrable f (μ.prod ν) ∧ (∫ z, f z ∂(μ.prod ν)) ≤ ∫ x, g x ∂μ := by
  have hl : Integrable (fun x => ∫ y, f (x,y) ∂ν) μ := by
    apply hg.mono' hm.integral_prod_right'
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => hn _))]
    exact hx.2
  have hi : Integrable f (μ.prod ν) := by
    rw [integrable_prod_iff hm]
    refine ⟨h.mono (fun _ hx => hx.1),?_⟩
    simpa only [Real.norm_of_nonneg (hn _)] using hl
  refine ⟨hi,?_⟩
  rw [integral_prod f hi]
  exact integral_mono_ae hl hg (h.mono fun _ hx => hx.2)

end Vacuum.Geometry.Spin.Spherical.Calc
