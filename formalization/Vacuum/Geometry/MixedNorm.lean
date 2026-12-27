module

public import Vacuum.Geometry.ShellSlices
import Mathlib.Tactic.Ring

/-!
Product of squared fields with the mixed top and low placements in
(8)–(9). F and G are measurable majorants, so one can use extensions
by zero on a truncated shell. The angular integral of G is taken
before its u supremum. It is never replaced by a stronger norm.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Filter Set

structure MixedHigh (G : Vec → ℝ) (A : ℝ) : Prop where
  measurable : Measurable G
  nonneg : ∀ x, 0 ≤ G x
  slices : ∃ H : ℝ → ℝ, Integrable H volume ∧ (∫ v, H v) ≤ A ∧
    ∀ᵐ v : ℝ, 0 ≤ H v ∧ ∀ᵐ u : ℝ,
      Integrable (fun θ : Angles => G ![u,v,θ 0,θ 1]) volume ∧
      (∫ θ : Angles, G ![u,v,θ 0,θ 1]) ≤ H v

structure MixedLow (F : ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  measurable : Measurable (Function.uncurry F)
  nonneg : ∀ v u, 0 ≤ F v u
  bound : 0 ≤ B
  slices : ∀ᵐ v : ℝ, Integrable (F v) volume ∧ (∫ u, F v u) ≤ B

def mixedField (G : Vec → ℝ) (F : ℝ → ℝ → ℝ) (x : Vec) :=
  G x * F (x 1) (x 0)

variable {G : Vec → ℝ} {F : ℝ → ℝ → ℝ} {A B : ℝ}

theorem mixed_integral (hg : MixedHigh G A) (hf : MixedLow F B) :
    Integrable (mixedField G F) volume ∧ (∫ x, mixedField G F x) ≤ A * B := by
  obtain ⟨H,hH,hA,hv⟩ := hg.slices
  let L : Slices → ℝ := fun q => G (rayMap.symm q) * F q.1 q.2.1
  have he : mixedField G F ∘ rayMap.symm = L := by
    funext q
    rcases q with ⟨v,u,θ⟩
    simp [Function.comp,mixedField,L,rayMap_symm]
  have hm : Measurable L := (hg.measurable.comp rayMap.symm.measurable).mul
    (hf.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hn (q : Slices) : 0 ≤ L q := mul_nonneg (hg.nonneg _) (hf.nonneg _ _)
  have hl : ∀ᵐ v : ℝ, Integrable (fun p => L (v,p)) volume ∧
      (∫ p, L (v,p)) ≤ H v * B := by
    filter_upwards [hv,hf.slices] with v hg' hf'
    have hy : ∀ᵐ u : ℝ, Integrable (fun θ : Angles => L (v,u,θ)) volume ∧
        (∫ θ : Angles, L (v,u,θ)) ≤ H v * F v u := by
      filter_upwards [hg'.2] with u hu
      simp only [L,rayMap_symm]
      refine ⟨hu.1.mul_const _,?_⟩
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hu.2 (hf.nonneg _ _)
    have tm : Measurable (fun p => L (v,p)) := hm.comp measurable_prodMk_left
    have ht := integral_prod_bound tm.aestronglyMeasurable
      (fun p => hn (v,p)) (hf'.1.const_mul (H v)) hy
    refine ⟨ht.1,ht.2.trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hf'.2 hg'.1
  have ha := integral_prod_bound hm.aestronglyMeasurable hn (hH.mul_const B) hl
  have hp := rayMap_preserving.symm rayMap
  refine ⟨(hp.integrable_comp_emb rayMap.symm.measurableEmbedding).mp (he.symm ▸ ha.1),?_⟩
  rw [← hp.integral_comp',show (fun q => mixedField G F (rayMap.symm q)) = L from he]
  apply ha.2.trans
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hA hf.bound

theorem mixed_volume {ν : Measure Vec} {D : ℝ}
    (hν : ν ≤ ENNReal.ofReal D • volume) (hD : 0 ≤ D)
    (hg : MixedHigh G A) (hf : MixedLow F B) :
    Integrable (mixedField G F) ν ∧ (∫ x, mixedField G F x ∂ν) ≤ D * (A * B) := by
  obtain ⟨hi,hh⟩ := mixed_integral hg hf
  have ht := hi.smul_measure (c:=ENNReal.ofReal D) ENNReal.ofReal_ne_top
  refine ⟨ht.mono_measure hν,?_⟩
  apply (integral_mono_measure hν
    (Eventually.of_forall fun _ => mul_nonneg (hg.nonneg _) (hf.nonneg _ _)) ht).trans
  rw [integral_smul_measure,ENNReal.toReal_ofReal hD,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hh hD

end Vacuum.Geometry.Spin.Spherical.Calc
