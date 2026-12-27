module

public import Vacuum.Geometry.FrontShiftSmall
import Mathlib.Tactic.Positivity

/-! Discharge moving-frame hypotheses on the actual normalized
launch atlas. Only the two closed unit squares have estimates, and
only those squares need a tangency check. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology

structure Gauge (n : ℕ) (M : Lorentz) (E : Tetrad) (a b e B : ℝ) : Prop where
  ray : RayBudget n M E (RatioBand.strip a b) e B
  front : ∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt M E x
  regular : ∀ v ∈ doubled, ∀ z, Reserve M E (n+1) (place 0 v z)

variable {M N : Lorentz} {E L : Tetrad} {e B a b v : ℝ} {n : ℕ}
    {f g : Vec → ℝ} {z : Point}

theorem Gauge.velocity_reg (h : Gauge n M E a b e B) (hv : v ∈ doubled) (z : Point) :
    DifferentiableAt ℝ (velocity E v) z := by
  have hd := ((h.regular v hv z).tetrad 1).differentiableAt (by simp)
  exact angles.differentiableAt.comp z (hd.comp z (place_deriv 0 v z).differentiableAt)

theorem Gauge.coordinates (h : Gauge n M E a b e B) (h₀ : (0:ℝ) ∈ Icc a b)
    (hv : v ∈ doubled) (hz : z ∈ disk) :
    E 1 (place 0 v z) 0 = 0 ∧ E 1 (place 0 v z) 1 = 1 := by
  have hm := RatioBand.tile hv (show (0:ℝ)/v ∈ Icc a b by rwa [zero_div]) z hz
  exact ⟨(h.front _ hm rfl).tangent (by decide),(h.ray.chart _ hm).v_coordinates.1⟩

theorem Gauge.all_coordinates (h : Gauge n M E a b e B) (l : Gauge n N L a b e B)
    (h₀ : (0:ℝ) ∈ Icc a b) (hj : Crosses E L) (hv : v ∈ doubled) (z : Point) :
    E 1 (place 0 v z) 0 = 0 ∧ E 1 (place 0 v z) 1 = 1 := by
  rcases cover z with hz|⟨hp,hi⟩
  · exact h.coordinates h₀ hv hz
  have he := hj v hv z hp
  rw [transition,chart_derivative (by rw [angle_place]; exact hp)] at he
  have ht := l.coordinates h₀ hv hi
  rw [he] at ht
  change (E 1 (place 0 v z) 0 + 0 = 0 ∧ E 1 (place 0 v z) 1 + 0 = 1) at ht
  simpa only [add_zero] using ht

theorem frames (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M N E L a b e B}, 0 ≤ B → a < b → (0:ℝ) ∈ Icc a b →
      Gauge n M E a b e B → Gauge n N L a b e B → Crosses E L → FrameBand E (C*B) := by
  obtain ⟨C,hC,hc⟩ := drift_estimate
  refine ⟨C,hC,?_⟩
  intro M N E L a b e B hB ha h₀ h l hj
  have hh := hc _ _ _ hB hj (mild_of_geometry hB hn h.ray ha h₀)
    (mild_of_geometry hB hn l.ray ha h₀)
  refine ⟨fun v hv y _ => ((h.regular v hv y).tetrad 1).of_le (by rw [← Nat.cast_one]; exact Nat.cast_le.mpr (by omega)),
    fun _ hv y _ => (h.all_coordinates l h₀ hj hv y).1,
    fun _ hv y _ => (h.all_coordinates l h₀ hj hv y).2,?_⟩
  exact fun _ hv => hh _ hv (fun y _ => h.velocity_reg hv y)
    (fun y _ => l.velocity_reg hv y)

theorem actual_frames (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M N E L f g a b e B}, 0 ≤ B → a < b → (0:ℝ) ∈ Icc a b →
      RayBudget n M E (RatioBand.strip a b) e B →
      RayBudget n N L (RatioBand.strip a b) e B →
      (∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt M E x) →
      (∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt N L x) →
      IncomingAtlas (ratios a b) n M N E L f g →
      IncomingAtlas (ratios a b) n N M L E g f →
      FrameBand E (C*B) ∧ FrameBand L (C*B) ∧ Crosses E L ∧ Crosses L E := by
  obtain ⟨C,hC,hc⟩ := frames hn
  refine ⟨C,hC,?_⟩
  intro M N E L f g a b e B hB ha h₀ he hl hu hv h l
  have hp (v : ℝ) (ht : v ∈ doubled) : (0,v) ∈ ratios a b :=
    ⟨ht,show (0:ℝ)/v ∈ Icc a b by rwa [zero_div]⟩
  have h₁ : Gauge n M E a b e B :=
    ⟨he,hu,fun v ht => (h.atlas _ (hp v ht)).regular₁⟩
  have h₂ : Gauge n N L a b e B :=
    ⟨hl,hv,fun v ht => (h.atlas _ (hp v ht)).regular₂⟩
  have hj := crosses_of_joined fun v ht => (h.atlas _ (hp v ht)).transition
  have hk := crosses_of_joined fun v ht => (l.atlas _ (hp v ht)).transition
  exact ⟨hc hB ha h₀ h₁ h₂ hj,hc hB ha h₀ h₂ h₁ hk,hj,hk⟩

end Vacuum.Geometry.Spin.Spherical.Round.Front
