module

public import Vacuum.Geometry.TiltIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
The incoming part of Step 1 after the tilted trace, boost and
drift have been transported. The conormal order is arbitrary.
The output is the extra angular derivative in volume and the
weighted mixed estimate for the very same physical incoming
shear. The radius of the same-side subinterval enters the
constant, not the threshold for low-order tilt smallness.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory

variable {K : Set Vec} {c : ℝ}

theorem incoming_recovery (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ, 0 < c →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M N E F f g z w e d B},
        tile T ⊆ K → Reached (tile T) c → IncomingAtlas T n M N E F f g →
        IncomingBudget n M E f z (tile T) e d B →
        IncomingBudget n N F g w (tile T) e d B → B^2 ≤ η →
        ((∫ x in tile T, angularSum n (Bm M E) x) +
          (∫ x in tile T, sumSq n (Bm M E) x) ≤ C*(e^2+d^2+B^4)) ∧
        Attains (tile T) (sumSq n (scaledField M E .Bm)) (C*(e^2+d^2+B^4)) := by
  obtain ⟨η,H,hη,hH,he⟩ := tilted_mass n hc hk
  refine ⟨η,hη,?_⟩
  intro c hc'
  obtain ⟨A,D,hA,hD,hu⟩ := tilted_upgrade n hc hk hc'
  refine ⟨max (A*H) (D*(1+H)),by positivity,?_⟩
  intro T M N E F f g z w e d B hs hr h h₁ h₂ hb
  have hl : 0 ≤ e^2+d^2+B^4 := by positivity
  have hh := Real.sq_sqrt (mul_nonneg hH hl)
  obtain ⟨hv,hm⟩ := hu (d:=Real.sqrt (H*(e^2+d^2+B^4))) hs h h₁.toRayBudget hr
    ((he hs h₁ h₂ hb).trans_eq hh.symm)
  rw [hh] at hv hm
  constructor
  · rw [← mul_assoc] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)
  · apply hm.mono
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD
    linarith only [sq_nonneg d]

end Vacuum.Geometry.Spin.Spherical.Round
