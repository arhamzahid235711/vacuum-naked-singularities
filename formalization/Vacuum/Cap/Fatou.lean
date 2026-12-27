module

public import Vacuum.Cap.Fubini
public import Vacuum.Cap.TrackNorm

/-! Transfer of finite nonnegative bulk and mixed integrals. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology MeasureTheory
open scoped ENNReal

theorem select_tail {α : Type*} {P Q : ℕ → α → Prop}
    (h₀ : ∀ j, ∃ a, P j a) (h : ∀ᶠ j in atTop, ∃ a, P j a ∧ Q j a) :
    ∃ a : ℕ → α, (∀ j, P j (a j)) ∧ ∀ᶠ j in atTop, Q j (a j) := by
  have he (j : ℕ) : ∃ a, P j a ∧ ((∃ b, P j b ∧ Q j b) → Q j a) := by
    by_cases hb : ∃ b, P j b ∧ Q j b
    · obtain ⟨a,ha,hh⟩ := hb
      exact ⟨a,ha,fun _ => hh⟩
    obtain ⟨a,ha⟩ := h₀ j
    exact ⟨a,ha,fun hj => (hb hj).elim⟩
  choose a ha hh using he
  exact ⟨a,ha,h.mono hh⟩

namespace Fatou

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : ℝ}

def lower (F : ℕ → α → ℝ) (p : α) :=
  liminf (fun j => ENNReal.ofReal (F j p)) atTop

theorem bound {F : ℕ → α → ℝ} (hB : 0 ≤ B)
    (h : ∀ j, Integrable (F j) μ ∧ 0 ≤ᵐ[μ] F j ∧ (∫ p, F j p ∂μ) ≤ B) :
    Integrable (fun p => (lower F p).toReal) μ ∧
      (∫ p, (lower F p).toReal ∂μ) ≤ B ∧ ∀ᵐ p ∂μ, lower F p < ∞ := by
  have hm (j : ℕ) : AEMeasurable (fun p => ENNReal.ofReal (F j p)) μ :=
    (h j).1.aemeasurable.ennreal_ofReal
  have hb : (∫⁻ p, lower F p ∂μ) ≤ ENNReal.ofReal B := by
    apply (lintegral_liminf_le' (u:=atTop) hm).trans
    refine liminf_le_of_frequently_le ?_
    exact (Eventually.of_forall fun j => by
      rw [← ofReal_integral_eq_lintegral_ofReal (h j).1 (h j).2.1]
      exact ENNReal.ofReal_le_ofReal (h j).2.2).frequently
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hl : AEMeasurable (lower F) μ := AEMeasurable.liminf hm
  have ha := ae_lt_top' hl hn
  exact ⟨integrable_toReal_of_lintegral_ne_top hl hn,by
    rw [integral_toReal hl ha]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hB),ha⟩

theorem integral {F : ℕ → α → ℝ} {f : α → ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ j in atTop, Integrable (F j) μ ∧ 0 ≤ᵐ[μ] F j ∧ (∫ p, F j p ∂μ) ≤ B)
    (hf : 0 ≤ᵐ[μ] f) (ht : ∀ᵐ p ∂μ, Tendsto (fun j => F j p) atTop (𝓝 (f p))) :
    Integrable f μ ∧ (∫ p, f p ∂μ) ≤ B := by
  let Q := fun (g : α → ℝ) => Integrable g μ ∧ 0 ≤ᵐ[μ] g ∧ (∫ p, g p ∂μ) ≤ B
  obtain ⟨J,hJ,he⟩ := select_tail (P:=fun _ g => Q g) (Q:=fun j g => g = F j)
    (fun _ => ⟨0,integrable_zero ..,Eventually.of_forall fun _ => le_rfl,by simpa⟩) (h.mono fun _ hj => ⟨_,hj,rfl⟩)
  obtain ⟨hi,hb,_⟩ := bound hB hJ
  have hfull : (fun p => (lower J p).toReal) =ᵐ[μ] f := by
    filter_upwards [ht,hf] with p hp hn
    have hm : Tendsto (fun j => J j p) atTop (𝓝 (f p)) :=
      hp.congr' (he.mono fun _ ht => congrFun ht.symm p)
    rw [lower,(ENNReal.tendsto_ofReal hm).liminf_eq,ENNReal.toReal_ofReal hn]
  exact ⟨hi.congr hfull,(integral_congr_ae hfull).symm.le.trans hb⟩

end Fatou
end Vacuum.Cap
