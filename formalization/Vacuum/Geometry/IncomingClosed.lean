module

public import Vacuum.Geometry.TransportPass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Transport, tilted Hodge recovery and signed primitive on the
same two-chart shell. The constant depends on the fixed patch,
derivative order and reach. The sizes of the data and curvature
are e, the bootstrap size is B. All displayed estimates are on
squares, so the resulting incoming bounds are of order e+B².
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory

variable {K : Set Vec} {n : ℕ}

theorem incoming_closed (hn : 1 ≤ n) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ, 0 < c →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M N E F f g z w e B}, (a b : InitialGraph (tile T)) →
        tile T ⊆ K → Reached (tile T) c → IncomingAtlas T n M N E F f g →
        StepBudget n M E f z (tile T) e B → StepBudget n N F g w (tile T) e B →
        a.mass (propagatedSize n M E f z) ≤ e^2 → b.mass (propagatedSize n N F g w) ≤ e^2 →
        B^2 ≤ η →
        Attains (tile T) (propagatedSize n M E f z) (C*(e^2+B^4)) ∧
        ((∫ x in tile T, angularSum n (Bm M E) x) +
          (∫ x in tile T, sumSq n (Bm M E) x) ≤ C*(e^2+B^4)) ∧
        Attains (tile T) (sumSq n (scaledField M E .Bm)) (C*(e^2+B^4)) := by
  obtain ⟨η,A,hη,hA,he⟩ := transport_pass hn hc hk
  obtain ⟨δ,hδ,hr⟩ := incoming_recovery n hc hk
  refine ⟨min η δ,lt_min hη hδ,?_⟩
  intro c hc'
  obtain ⟨H,hH,hh⟩ := hr c hc'
  have ht := kernelMass_nonneg
  let C := H*(1+2*(A*kernelMass))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨max A C,by positivity,?_⟩
  intro T M N E F f g z w e B a b hs hc'' h h₁ h₂ ha hb hl
  obtain ⟨hl₁,hl₂⟩ := le_min_iff.mp hl
  have h₃ := he hs h₁ hl₁ (h₁.anchor a ha)
  have h₄ := he hs h₂ hl₁ (h₂.anchor b hb)
  have hp : 0 ≤ e^2+B^4 := by positivity
  have hd := Real.sq_sqrt (show 0 ≤ 2*((A*(e^2+B^4))*kernelMass) by positivity)
  obtain ⟨hi,hm⟩ := hh hs hc'' h (h₁.upgraded h₃ hd.symm.le)
    (h₂.upgraded h₄ hd.symm.le) hl₂
  have hu : H*(e^2+2*(A*(e^2+B^4)*kernelMass)+B^4) ≤ max A C * (e^2+B^4) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
    unfold C
    exact le_of_eq (by ring)
  rw [hd] at hi hm
  exact ⟨h₃.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),hi.trans hu,hm.mono hu⟩

end Vacuum.Geometry.Spin.Spherical.Round
