module

public import Vacuum.Cap.Fatou

/-!
An actual majorant for the limiting mixed norm. The approximating
majorants have no common bound pointwise and need not converge.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Fatou

open Geometry Spin Shell Spherical Round Calc Set Filter Topology MeasureTheory
open scoped ENNReal

variable {B : ℝ} {F : ℕ → ℝ → ℝ → ℝ} {G : ℕ → Vec → ℝ} {g : Vec → ℝ}

def profile (F : ℕ → ℝ → ℝ → ℝ) (v u : ℝ) := lower (fun j => F j v) u

def finite (F : ℕ → ℝ → ℝ → ℝ) (v u : ℝ) := (profile F v u).toReal

theorem measurable_profile (h : ∀ j, MixedLow (F j) B) :
    Measurable (Function.uncurry (profile F)) :=
  Measurable.liminf (fun j => (h j).measurable.ennreal_ofReal)

theorem pass (h : ∀ j, MixedLow (F j) B) :
    MixedLow (finite F) B ∧ ∀ᵐ v : ℝ, ∀ᵐ u : ℝ, profile F v u < ∞ := by
  have ht : ∀ᵐ v : ℝ, (Integrable (finite F v) volume ∧
      (∫ u, finite F v u) ≤ B) ∧ ∀ᵐ u : ℝ, profile F v u < ∞ := by
    filter_upwards [ae_all_iff.mpr fun j => (h j).slices] with v hv
    obtain ⟨hi,hb,hh⟩ := bound (F:=fun j => F j v) (h 0).bound
      (fun j => ⟨(hv j).1,Eventually.of_forall ((h j).nonneg v),(hv j).2⟩)
    exact ⟨⟨hi,hb⟩,hh⟩
  exact ⟨⟨(measurable_profile h).ennreal_toReal,fun _ _ => ENNReal.toReal_nonneg,
    (h 0).bound,ht.mono fun _ hv => hv.1⟩,ht.mono fun _ hv => hv.2⟩

theorem pointwise (h : ∀ j, MixedLow (F j) B) :
    ∀ᵐ x : Vec, profile F (x 1) (x 0) < ∞ := by
  have hm : Measurable (fun t : Slices => profile F t.1 t.2.1) :=
    (measurable_profile h).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have ht : ∀ᵐ t : Slices, profile F t.1 t.2.1 < ∞ := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_lt hm measurable_const)).mpr ?_
    filter_upwards [(pass h).2] with v hv
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_lt
      (hm.comp measurable_prodMk_left) measurable_const)).mpr ?_
    exact hv.mono fun _ hu => Eventually.of_forall fun _ => hu
  simpa only [rayMap_apply] using rayMap_preserving.quasiMeasurePreserving.ae ht

theorem retreat {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : ℕ → α → Prop}
    (h : ∀ᶠ j in atTop, ∀ᵐ p ∂μ, P j p) :
    ∀ᵐ p ∂μ, ∀ᶠ j in atTop, P j p := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have ht : ∀ᵐ p ∂μ, ∀ j : {n : ℕ // N ≤ n}, P j.1 p :=
    ae_all_iff.mpr fun j => hN _ j.2
  exact ht.mono fun p hp => eventually_atTop.2 ⟨N,fun n hn => hp ⟨n,hn⟩⟩

theorem majorize {p : Vec} (hf : profile F (p 1) (p 0) < ∞)
    (hh : ∀ᶠ j in atTop, G j p ≤ F j (p 1) (p 0))
    (hg : Tendsto (fun j => G j p) atTop (𝓝 (g p))) (hn : 0 ≤ g p) :
    g p ≤ finite F (p 1) (p 0) := by
  have he : ENNReal.ofReal (g p) ≤ profile F (p 1) (p 0) := by
    rw [← (ENNReal.tendsto_ofReal hg).liminf_eq]
    exact liminf_le_liminf (hh.mono fun _ hj => ENNReal.ofReal_le_ofReal hj)
  exact (ENNReal.toReal_ofReal hn).symm.le.trans (ENNReal.toReal_mono hf.ne he)

theorem zero (hB : 0 ≤ B) : MixedLow (fun _ _ => 0) B :=
  ⟨measurable_const,fun _ _ => le_rfl,hB,
    Eventually.of_forall fun _ => ⟨integrable_zero ..,by simpa⟩⟩

theorem mixed {μ : Measure Vec} (hμ : μ ≪ volume) (hB : 0 ≤ B)
    (h : ∀ᶠ j in atTop, ∃ F, MixedLow F B ∧ ∀ᵐ x ∂μ, G j x ≤ F (x 1) (x 0))
    (hg : ∀ᵐ x ∂μ, Tendsto (fun j => G j x) atTop (𝓝 (g x))) (hn : 0 ≤ᵐ[μ] g) :
    ∃ F, MixedLow F B ∧ ∀ᵐ x ∂μ, g x ≤ F (x 1) (x 0) := by
  obtain ⟨F,hF,hG⟩ := select_tail (P:=fun _ F => MixedLow F B)
    (Q:=fun j F => ∀ᵐ x ∂μ, G j x ≤ F (x 1) (x 0)) (fun _ => ⟨_,zero hB⟩) h
  refine ⟨finite F,(pass hF).1,?_⟩
  filter_upwards [retreat hG,hμ.ae_le (pointwise hF),hg,hn] with x hx hp ht hz
  exact majorize hp hx ht hz

end Vacuum.Cap.Fatou
