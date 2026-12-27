module

public import Vacuum.Geometry.ScaledPrimitive
import Mathlib.Tactic.FinCases

/-!
The projection used in the L²_v L∞_u L²_angle transport estimates.
An integrable squared source, integrated on full u fibers, gives
a MixedHigh majorant with precisely its original total mass.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter MeasureTheory Set

abbrev RayLabels := ℝ × Angles

def separate : Vec ≃ᵐ ℝ × RayLabels :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0))

theorem separate_apply (x : Vec) : separate x = (x 0,x 1,![x 2,x 3]) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

theorem separate_symm (u v : ℝ) (θ : Angles) :
    separate.symm (u,v,θ) = ![u,v,θ 0,θ 1] := by
  apply separate.injective
  rw [separate.apply_symm_apply,separate_apply]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

theorem separate_preserving : MeasurePreserving separate volume volume := by
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hq := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  exact hp.trans (MeasurePreserving.prod (MeasurePreserving.id volume) hq)

def fiber (G : Vec → ℝ) (w : RayLabels) (u : ℝ) := G (separate.symm (u,w))

def fiberTotal (G : Vec → ℝ) (w : RayLabels) := ∫ u, fiber G w u

def across (G : Vec → ℝ) (x : Vec) := fiberTotal G (separate x).2

variable {G : Vec → ℝ}

theorem fiber_total_measurable (hg : Measurable G) : Measurable (fiberTotal G) :=
  (hg.comp separate.symm.measurable).stronglyMeasurable.integral_prod_left'.measurable

theorem fiber_total_nonneg (hn : 0 ≤ G) (w : RayLabels) : 0 ≤ fiberTotal G w :=
  integral_nonneg fun _ => hn _

theorem separated_integrable (hi : Integrable G volume) :
    Integrable (G ∘ separate.symm) ((volume : Measure ℝ).prod (volume : Measure RayLabels)) :=
  ((separate_preserving.symm separate).integrable_comp_emb
    separate.symm.measurableEmbedding).mpr hi

theorem fiber_integrable (hi : Integrable G volume) :
    ∀ᵐ x : Vec, Integrable (fiber G (separate x).2) volume :=
  (Measure.quasiMeasurePreserving_snd.comp separate_preserving.quasiMeasurePreserving).ae
    (separated_integrable hi).prod_left_ae

theorem fiber_total_integrable (hi : Integrable G volume) :
    Integrable (fiberTotal G) ((volume : Measure ℝ).prod (volume : Measure Angles)) :=
  (separated_integrable hi).integral_prod_right

theorem fiber_total_integral (hi : Integrable G volume) :
    (∫ v : ℝ, ∫ θ : Angles, fiberTotal G (v,θ)) = ∫ x, G x := by
  rw [← integral_prod _ (fiber_total_integrable hi)]
  exact (integral_prod_symm _ (separated_integrable hi)).symm.trans
    ((separate_preserving.symm separate).integral_comp' _)

theorem label_exact (u v : ℝ) (θ : Angles) : (separate ![u,v,θ 0,θ 1]).2 = (v,θ) := by
  rw [← separate_symm,separate.apply_symm_apply]

theorem across_mixed (hg : Measurable G) (hn : 0 ≤ G) (hi : Integrable G volume) :
    MixedHigh (across G) (∫ x, G x) := by
  refine ⟨(fiber_total_measurable hg).comp separate.measurable.snd,
    fun _ => fiber_total_nonneg hn _,fun v => ∫ θ, fiberTotal G (v,θ),
    (fiber_total_integrable hi).integral_prod_left,(fiber_total_integral hi).le,?_⟩
  filter_upwards [(fiber_total_integrable hi).prod_right_ae] with v hv
  refine ⟨integral_nonneg fun _ => fiber_total_nonneg hn _,Eventually.of_forall fun u => ?_⟩
  simp only [across,label_exact]
  exact ⟨hv,le_rfl⟩

end Vacuum.Geometry.Spin.Spherical.Calc
