module

public import Vacuum.Global.ConformalSign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Clock and critical-point estimates on a finite reduced cylinder

The base is a graph 0 < T = H < π. Time τ runs from 0 to π. At its
far cap the model derivative ∂τΘ₀ is positive. At every possible
zero of that derivative the combination 2s₀+Θ₀ is strictly negative.
These two observations are stable under perturbation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Vacuum.Global.Cylinder
variable {W : Type*} {K : Set W} {H : W → ℝ} {d : ℝ}

def full (K : Set W) := Icc (0 : ℝ) π ×ˢ K

/-- The model's quantitative clock margin, before perturbation. -/
structure Margin (K : Set W) (H : W → ℝ) (d : ℝ) : Prop where
  positive : 0 < d
  start : ∀ x ∈ K, 3*d ≤ sin (H x)
  strip : ∀ z ∈ full K, 3*d ≤ max |sin (H z.2 + z.1)| (-cos (H z.2 + z.1))

theorem model_positive {t : ℝ} (ht : 0 < t) (ht' : t < π + π) :
    0 < max |sin t| (-cos t) := by
  rcases lt_trichotomy t π with h|h|h
  · exact lt_of_lt_of_le (abs_pos.mpr (sin_pos_of_pos_of_lt_pi ht h).ne') (le_max_left _ _)
  · rw [h,cos_pi]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (show t-π < π by linarith)
  have hn : sin t = -sin (t-π) := by simp
  exact lt_of_lt_of_le (abs_pos.mpr (hn.trans_ne (neg_ne_zero.mpr hp.ne'))) (le_max_left _ _)

theorem margin [TopologicalSpace W] (hc : IsCompact K) (hH : ContinuousOn H K)
    (ht : ∀ x ∈ K, H x ∈ Ioo 0 π) : ∃ d, Margin K H d := by
  have hpos (x : W) (hx : x ∈ K) : 0 < sin (H x) :=
    sin_pos_of_pos_of_lt_pi (ht x hx).1 (ht x hx).2
  obtain ⟨a,ha,hA⟩ := hc.exists_forall_le' (continuous_sin.comp_continuousOn hH) hpos
  have hT : ContinuousOn (fun z : ℝ × W => H z.2 + z.1) (full K) :=
    (hH.comp continuous_snd.continuousOn (show MapsTo Prod.snd (full K) K from fun _ hz => hz.2)).add continuous_fst.continuousOn
  have hT' : ContinuousOn (fun z : ℝ × W => max |sin (H z.2 + z.1)| (-cos (H z.2 + z.1)))
      (full K) := (continuous_sin.comp_continuousOn hT).abs.sup
    (continuous_cos.comp_continuousOn hT).neg
  have hc' : IsCompact (full K) := isCompact_Icc.prod hc
  obtain ⟨b,hb,hB⟩ := hc'.exists_forall_le' hT' (a := 0) (by
    intro z hz
    exact model_positive (add_pos_of_pos_of_nonneg (ht _ hz.2).1 hz.1.1)
      (add_lt_add_of_lt_of_le (ht _ hz.2).2 hz.1.2))
  refine ⟨min a b / 3,?_,?_,?_⟩
  · positivity
  · intro x hx
    have he := hA x hx
    simp only [Function.comp_apply] at he
    linarith only [min_le_left a b,he]
  · intro z hz
    have he := hB z hz
    linarith only [min_le_right a b,he]

/-- Two consequences of C¹ closeness of Θ to the model and C⁰ closeness
of the scalar field s. They use 2s₀+Θ₀ = 2 cos T. -/
structure Near (K : Set W) (H : W → ℝ) (d : ℝ)
    (Θ F s : ℝ × W → ℝ) : Prop where
  slope : ∀ z ∈ full K, |F z + sin (H z.2 + z.1)| ≤ d
  pair : ∀ z ∈ full K, |2*s z + Θ z - 2*cos (H z.2 + z.1)| ≤ d

namespace Margin
variable {Θ F s : ℝ × W → ℝ} (h : Margin K H d) (hn : Near K H d Θ F s)
include h hn

theorem low {x : W} (hx : x ∈ K) : F (0,x) < 0 := by
  have he := (abs_le.mp (hn.slope (0,x) ⟨⟨le_rfl,pi_pos.le⟩,hx⟩)).2
  simp only [add_zero] at he
  linarith only [h.positive,h.start _ hx,he]

theorem high {x : W} (hx : x ∈ K) : 0 < F (π,x) := by
  have he := (abs_le.mp (hn.slope (π,x) ⟨⟨pi_pos.le,le_rfl⟩,hx⟩)).1
  simp only [sin_add_pi] at he
  linarith only [h.positive,h.start _ hx,he]

theorem critical {z : ℝ × W} (hz : z ∈ full K) (hp : 0 ≤ Θ z) (hf : |F z| ≤ d) :
    s z < 0 := by
  have hs : |sin (H z.2 + z.1)| ≤ 2*d := by
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hn.slope _ hz)
    obtain ⟨h₃,h₄⟩ := abs_le.mp hf
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  rcases le_max_iff.mp (h.strip _ hz) with he|he
  · linarith only [hs,he,h.positive]
  linarith only [(abs_le.mp (hn.pair _ hz)).2,he,hp,h.positive]

end Margin
end Vacuum.Global.Cylinder
