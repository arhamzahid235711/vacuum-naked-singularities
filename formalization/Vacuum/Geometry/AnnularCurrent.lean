module

public import Vacuum.Geometry.AnnularBulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The full signed, spherical, high-order estimate for a smooth
incoming-affine vacuum annulus in UE-002. Only the two unit squares
are measured. There is no derivative loss on a change of chart and
no unmeasured normal flux through u=0.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Set Filter Shell
open scoped Topology

def highMeasurements (n : ℕ) (a b B : ℝ) (M : Lorentz) (E : Tetrad) :=
  annularMass n a b M E ≤ B^2 ∧
  (∫ x in RatioBand.strip a b, angularSum n (Bm M E) x) ≤ B^2 ∧
  Attains (RatioBand.strip a b) (geometrySum n M E) (B^2) ∧
  Attains (RatioBand.strip a b) (angularSum n (Cbar M E)) (B^2)

theorem annular_current (n : ℕ) (hn : 8 ≤ n) :
    ∃ δ d A : ℝ, 0 < δ ∧ 0 < d ∧ 0 ≤ A ∧
    ∀ {M N : Lorentz} {E F : Tetrad} {a b B : ℝ},
      -1 ≤ a → a ≤ -(1/2) → 0 ≤ b → b ≤ 1/3 →
      SmoothPiece M E n (window a b) → SmoothPiece N F n (window a b) →
      M.IsVacuum → N.IsVacuum →
      (∀ x ∈ window a b ∩ collar, TransitionAt M N E F changeChart changePhase x) →
      (∀ y ∈ RatioBand.strip a b, ∀ᶠ z in 𝓝 y, E 0 z = axis 0) →
      (∀ y ∈ RatioBand.strip a b, ∀ᶠ z in 𝓝 y, F 0 z = axis 0) →
      highMeasurements n a b B M E → highMeasurements n a b B N F →
      0 ≤ B → B ≤ δ → ∀ C : Cutoff,
      annularFaces a b M (hierarchy n C M E) + annularFaces a b N (hierarchy n C N F) +
      d*C.μ*(annularMass n a b M E + annularMass n a b N F) ≤ A*B^4 := by
  obtain ⟨L,hL,hl⟩ := annular_recovery n hn
  obtain ⟨δ,d,A,hδ,hd,hA,he⟩ := blended_estimate n
  have hLp := zero_lt_one.trans_le hL
  refine ⟨min δ (1/32) / L,d,2*A*L^4,by positivity,hd,by positivity,?_⟩
  intro M N E F a b B ha hu hv hb hM hN hm hn ht hE hF hG hH hB hs C
  have h₀ : a ≤ 0 := by linarith
  have hw : Window n M N E F a b :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,window_range (h₀.trans hv),hM,hN,hm,hn,ht⟩
  have h₁ := hM.smaller (RatioBand.compact _ _) (to_window a b)
  have h₂ := hN.smaller (RatioBand.compact _ _) (to_window a b)
  have hsmall := le_min_iff.mp ((le_div_iff₀' hLp).mp hs)
  have hy := hl h₁ hm hE ha hu hv hb hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 hB hsmall.2
  have hz := hl h₂ hn hF ha hu hv hb hH.1 hH.2.1 hH.2.2.1 hH.2.2.2 hB hsmall.2
  rw [← annular_gauss hw h₀ hv]
  linear_combination he h₁ hy hsmall.1 C + he h₂ hz hsmall.1 C

end Vacuum.Geometry.Spin.Spherical.Round
