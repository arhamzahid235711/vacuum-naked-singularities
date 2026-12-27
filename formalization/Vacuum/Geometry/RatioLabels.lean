module

public import Vacuum.Geometry.LaunchFaces
public import Vacuum.Geometry.FrontEnlargement
import Mathlib.Tactic.FinCases

/-! Ratio face measures in ray labels, with no integration over
an artificial radial collar outside the physical two-chart atlas. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

def ratioEquiv : FacePoint ≃ᵐ RayLabels :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0

def wide : Set RayLabels := doubled ×ˢ square 2

theorem wide_compact : IsCompact wide := isCompact_Icc.prod isCompact_Icc

theorem ratio_domain (a b : ℝ) :
    faceDomain a b 0 = ratioEquiv ⁻¹' wide := by
  ext y
  constructor
  · intro h
    refine ⟨⟨h.1 0,h.2 0⟩,?_,?_⟩
    · intro i; fin_cases i
      · exact h.1 1
      · exact h.1 2
    · intro i; fin_cases i
      · exact h.2 1
      · exact h.2 2
  intro h
  constructor <;> intro i <;> fin_cases i
  · exact h.1.1
  · exact h.2.1 0
  · exact h.2.1 1
  · exact h.1.2
  · exact h.2.2 0
  · exact h.2.2 1

theorem face_ratio_point (t : ℝ) (y : FacePoint) :
    facePoint 0 t y = atRatio t (ratioEquiv y) := by
  funext i
  fin_cases i
  · change liftFace 0 t y 0 * Wedge.ratio.width (liftFace 0 t y) = _
    rw [RatioBand.width]
    rfl
  · rfl
  · rfl
  · rfl

theorem ratio_face (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a b t : ℝ) :
    Wedge.ratio.face M (localize (hierarchy n C M E)) (Round.base a) (top b) 0 t =
      ∫ w in wide, faceValue n C M E (sloped t) (atRatio t w) := by
  rw [face_ratio,faceIntegral,ratio_domain]
  simp only [face_ratio_point]
  have hp : MeasurePreserving ratioEquiv volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  exact (hp.restrict_preimage wide_compact.measurableSet).integral_comp'
    (faceValue n C M E (sloped t) ∘ atRatio t)

theorem wide_at {a b t : ℝ} (ht : t ∈ Icc a b) {w : RayLabels} (hw : w ∈ wide) :
    atRatio t w ∈ window a b := by
  exact window_iff.mpr ⟨hw.1,show t*w.1/w.1 ∈ Icc a b from
    (mul_div_cancel_right₀ _ (zero_lt_one.trans_le hw.1.1).ne') ▸ ht,
    ⟨hw.2.1 0,hw.2.2 0⟩,⟨hw.2.1 1,hw.2.2 1⟩⟩

theorem fixed_angle {G : RayLabels → ℝ} {s : Set Point} (hs : IsCompact s)
    (hg : ContinuousOn G (doubled ×ˢ s)) {v : ℝ} (hv : v ∈ doubled) :
    IntegrableOn (fun z => G (v,z)) s volume :=
  (hg.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => ⟨hv,hz⟩)).integrableOn_compact hs

theorem wide_enlarge {G P Q : RayLabels → ℝ} (hg : ContinuousOn G wide)
    (hp : ContinuousOn P chartLabels) (hq : ContinuousOn Q chartLabels)
    (hn : ∀ w ∈ chartLabels, 0 ≤ Q w)
    (h₁ : ∀ w ∈ chartLabels, G w ≤ P w)
    (h₂ : ∀ w ∈ wide, w.2 ∉ disk → G w ≤ Q (w.1,invert w.2)) :
    (∫ w in wide, G w) ≤ (∫ w in chartLabels, P w) + 64 * (∫ w in chartLabels, Q w) := by
  have hi : IntegrableOn G wide := hg.integrableOn_compact wide_compact
  have hj : IntegrableOn P chartLabels := hp.integrableOn_compact labels_compact
  have hk : IntegrableOn Q chartLabels := hq.integrableOn_compact labels_compact
  refine (setIntegral_prod _ hi).trans_le ?_
  refine le_trans ?_ (add_le_add (setIntegral_prod _ hj).symm.le
    (mul_le_mul_of_nonneg_left (setIntegral_prod _ hk).symm.le (by norm_num : (0:ℝ) ≤ 64)))
  have hp' {F : RayLabels → ℝ} {s : Set Point}
      (hf : IntegrableOn F (doubled ×ˢ s)) :
      IntegrableOn (fun v => ∫ z in s, F (v,z)) doubled volume := by
    have ht : Integrable F ((volume.restrict doubled).prod (volume.restrict s)) := by
      rw [Measure.prod_restrict]
      exact hf
    exact ht.integral_prod_left
  have hl := (hp' hj).fun_add ((hp' hk).const_mul 64)
  refine (setIntegral_mono_on (hp' hi) hl measurableSet_Icc ?_).trans_eq ?_
  · intro v hv
    exact Front.enlarge (fixed_angle isCompact_Icc hg hv)
      (fixed_angle isCompact_Icc hp hv) (fixed_angle isCompact_Icc hq hv)
      (fun _ hz => hn _ ⟨hv,hz⟩) (fun _ hz => h₁ _ ⟨hv,hz⟩) (fun z hz => h₂ (v,z) ⟨hv,hz⟩)
  rw [integral_add (hp' hj) ((hp' hk).const_mul 64),integral_const_mul]

end Vacuum.Geometry.Spin.Spherical.Launch
