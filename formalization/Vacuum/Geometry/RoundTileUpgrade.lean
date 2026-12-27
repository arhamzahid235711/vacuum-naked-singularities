module

public import Vacuum.Geometry.RoundTileGain
public import Vacuum.Geometry.RayBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The incoming shear part of geometric recovery after the tilted
Codazzi error and the tilted trace gradient have been estimated.
The mixed conclusion does not assume any improved unweighted
control of the shear, including at a starting cut.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory

def ratios (a b : ℝ) : Set BasePlane :=
  {p | p.2 ∈ Icc (1:ℝ) 2 ∧ p.1/p.2 ∈ Icc a b}

theorem tile_ratios (a b : ℝ) : tile (ratios a b) = RatioBand.strip a b := by
  ext x
  rw [tile_iff,RatioBand.strip_iff]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2,⟨h.2.1 0,h.2.2 0⟩,h.2.1 1,h.2.2 1⟩
  · rintro ⟨hv,hs,h₂,h₃⟩
    refine ⟨⟨hv,hs⟩,?_⟩
    constructor <;> intro i <;> fin_cases i
    · exact h₂.1
    · exact h₃.1
    · exact h₂.2
    · exact h₃.2

theorem ratios_compact (a b : ℝ) : IsCompact (ratios a b) := by
  let q : Vec → BasePlane := fun x => (x 0,x 1)
  have he : ratios a b = q '' RatioBand.strip a b := by
    ext p
    constructor
    · intro hp
      exact ⟨place p.1 p.2 0,RatioBand.tile hp.1 hp.2 _
        (by constructor <;> intro i <;> simp),rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(RatioBand.strip_iff.mp hx).1,(RatioBand.strip_iff.mp hx).2.1⟩
  rw [he]
  exact (RatioBand.compact a b).image (by unfold q; fun_prop)

def incomingMass (n : ℕ) (M N : Lorentz) (E F : Tetrad) (f g : Vec → ℝ)
    (S : Set Vec) :=
  (∫ x in S, angularSum n (deltaTrace M E f) x) +
  (∫ x in S, angularSum n (deltaTrace N F g) x) +
  (∫ x in S, sumSq n (deltaSource M E f) x) +
  (∫ x in S, sumSq n (deltaSource N F g) x)

variable {c : ℝ} {K : Set Vec}

theorem tilted_upgrade (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (hc' : 0 < c) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ {T M N E F f g e d B},
      tile T ⊆ K → IncomingAtlas T n M N E F f g →
      RayBudget n M E (tile T) e B → Reached (tile T) c →
      incomingMass n M N E F f g (tile T) ≤ d^2 →
      ((∫ x in tile T, angularSum n (Bm M E) x) +
        (∫ x in tile T, sumSq n (Bm M E) x) ≤ A * d^2) ∧
      Attains (tile T) (sumSq n (scaledField M E .Bm)) (D*(e^2 + d^2 + B^4)) := by
  obtain ⟨A,hA,ha⟩ := tilted_integral n hc hk
  obtain ⟨C,hC,hc''⟩ := incoming_upgrade n hc hk hc'
  refine ⟨A,C*(1+A),hA,by positivity,?_⟩
  intro T M N E F f g e d B hs h hr hu hd
  have hb := (ha hs h).trans (mul_le_mul_of_nonneg_left hd hA)
  refine ⟨hb,?_⟩
  have hn : 0 ≤ ∫ x in tile T, angularSum n (Bm M E) x := integral_nonneg (angularSum_nonneg n (Bm M E))
  have hi := (le_add_of_nonneg_left hn).trans hb
  have hh := Real.sq_sqrt (mul_nonneg hA (sq_nonneg d))
  apply (hc'' (d:=Real.sqrt (A*d^2)) hs hr hu (hi.trans_eq hh.symm)).mono
  rw [hh,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [sq_nonneg d,mul_nonneg hA (sq_nonneg e),mul_nonneg hA (sq_nonneg (B^2))]

end Vacuum.Geometry.Spin.Spherical.Round
