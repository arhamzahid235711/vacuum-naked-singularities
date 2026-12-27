module

public import Vacuum.Geometry.RayBudget
import Mathlib.Tactic.Positivity

/-!
Algebra for majorants with angular integration before the essential
supremum in the affine coordinate. The high majorant itself may
vary with u and need not belong to L¹ on all of spacetime.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Filter Set

variable {G H F J : Vec → ℝ} {A B c : ℝ} {S : Set Vec}

theorem MixedHigh.add (hg : MixedHigh G A) (hh : MixedHigh H B) :
    MixedHigh (fun x => G x + H x) (A+B) := by
  obtain ⟨P,hi,hp,hv⟩ := hg.slices
  obtain ⟨Q,hj,hq,hu⟩ := hh.slices
  refine ⟨hg.measurable.add hh.measurable,fun x => add_nonneg (hg.nonneg _) (hh.nonneg _),
    fun v => P v + Q v,hi.fun_add hj,?_,?_⟩
  · rw [integral_add hi hj]
    exact add_le_add hp hq
  filter_upwards [hv,hu] with v hv' hu'
  refine ⟨add_nonneg hv'.1 hu'.1,?_⟩
  filter_upwards [hv'.2,hu'.2] with u ha hb
  refine ⟨ha.1.fun_add hb.1,?_⟩
  rw [integral_add ha.1 hb.1]
  exact add_le_add ha.2 hb.2

theorem MixedHigh.scale (hg : MixedHigh G A) (hc : 0 ≤ c) :
    MixedHigh (fun x => c * G x) (c*A) := by
  obtain ⟨P,hi,hp,hv⟩ := hg.slices
  refine ⟨measurable_const.mul hg.measurable,fun x => mul_nonneg hc (hg.nonneg _),
    fun v => c * P v,hi.const_mul c,?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hp hc
  filter_upwards [hv] with v hv'
  refine ⟨mul_nonneg hc hv'.1,?_⟩
  filter_upwards [hv'.2] with u ha
  refine ⟨ha.1.const_mul c,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ha.2 hc

theorem MixedHigh.label {P : RayLabels → ℝ} (hm : Measurable P) (hn : ∀ w, 0 ≤ P w)
    (hi : Integrable P volume) :
    MixedHigh (fun x => P (separate x).2) (∫ w, P w) := by
  change Integrable P ((volume : Measure ℝ).prod (volume : Measure Angles)) at hi
  refine ⟨hm.comp separate.measurable.snd,fun _ => hn _,fun v => ∫ θ, P (v,θ),
    hi.integral_prod_left,(integral_prod P hi).symm.le,?_⟩
  filter_upwards [hi.prod_right_ae] with v hv
  refine ⟨integral_nonneg fun _ => hn _,Eventually.of_forall fun u => ?_⟩
  simp only [label_exact]
  exact ⟨hv,le_rfl⟩

theorem Attains.add (hf : Attains S F A) (hj : Attains S J B) :
    Attains S (fun x => F x + J x) (A+B) := by
  obtain ⟨G,hg,ha⟩ := hf
  obtain ⟨H,hh,hb⟩ := hj
  exact ⟨_,hg.add hh,(ha.and hb).mono fun _ h => add_le_add h.1 h.2⟩

theorem Attains.lower (hf : Attains S F A) (h : ∀ᵐ x ∂volume.restrict S, J x ≤ F x) :
    Attains S J A := by
  obtain ⟨G,hg,ha⟩ := hf
  exact ⟨G,hg,(h.and ha).mono fun _ h => h.1.trans h.2⟩

theorem Attains.scale (hf : Attains S F A) (hc : 0 ≤ c) :
    Attains S (fun x => c * F x) (c*A) := by
  obtain ⟨G,hg,ha⟩ := hf
  exact ⟨_,hg.scale hc,ha.mono fun _ h => mul_le_mul_of_nonneg_left h hc⟩

end Vacuum.Geometry.Spin.Spherical.Calc
