module

public import Vacuum.Geometry.DoubledOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A strict factor on the future null portion of the top. The
positive-ratio term is the exact weighted current, with no sign
assumption. All constants are scale-independent. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

theorem weighted_blend (n : ℕ) :
    ∃ δ d A : ℝ, 0 < δ ∧ 0 < d ∧ 0 ≤ A ∧
    ∀ {M : Lorentz} {E : Tetrad} {a b ε : ℝ},
      SmoothPiece M E n (RatioBand.strip a b) →
      RecoveryNorms n M E (M.volumeOn (RatioBand.strip a b)) RatioBand.full 256 ε →
      ε ≤ δ → ∀ {C : Cutoff} {q : ℝ}, gain C q →
      weightedVolume n C q a b M E + d*C.μ*annularMass n a b M E ≤ A*ε^4 := by
  have hc := RatioBand.compact (-1) (1/3)
  have hk := RatioBand.included
  obtain ⟨B,hB,hb⟩ := recovered_shell n hc hk (by norm_num : (0:ℝ) ≤ 256)
  obtain ⟨A,hA,ha⟩ := weighted_integral n
  obtain ⟨H,hH,hh⟩ := comparison_integral n hc hk
  have hp : 0 < B := by linarith
  have ht : 0 < H := by linarith
  have hr := partition_base
  refine ⟨1/32768/B,1/(512*H)*(Real.smoothTransition (2/9)/64),
    A*B^4,by positivity,by positivity,by positivity,?_⟩
  intro M E a b ε h hn he C q hq
  have hv := (le_div_iff₀' hp).mp he
  have hs := hb (hn.thin (blended_le _)) hv
  have hi := (scaled_integrable h C q).mono_measure (blended_le _)
  have hj := ha hs hq hi
  have hm := C.size.1
  have he' : ε ≤ 1/32 :=
    (le_mul_of_one_le_left hn.nonneg hB).trans (hv.trans (by norm_num))
  have hd := (mul_le_mul_of_nonneg_left (blended_mass h hn he')
    (show 0 ≤ C.μ/(256*H) by positivity)).trans (hh hs C)
  unfold weightedVolume
  linear_combination hj + hd / 2

theorem weighted_annulus (hn : 8 ≤ n) :
    ∃ δ d A : ℝ, 0 < δ ∧ 0 < d ∧ 0 ≤ A ∧
      ∀ {M E f z a b B c}, Moving n M E f z a b B → SignedBand a b → 0 ≤ B → B ≤ δ →
      0 ≤ c → c ≤ b → ∀ {C : Cutoff} {q : ℝ}, gain C q →
      weightedVolume n C q a c M E + d*C.μ*annularMass n a c M E ≤ A*B^4 := by
  obtain ⟨L,hL,hl⟩ := annular_recovery n hn
  obtain ⟨δ,d,A,hδ,hd,hA,he⟩ := weighted_blend n
  have hp := zero_lt_one.trans_le hL
  refine ⟨min δ (1/32) / L,d,A*L^4,by positivity,hd,by positivity,?_⟩
  intro M E f z a b B c h hs hB hb hc ht C q hq
  have hm := h.measured le_rfl ht
  have hw := h.toSmoothPiece.smaller (RatioBand.compact ..) (narrower le_rfl ht)
  have hh := le_min_iff.mp ((le_div_iff₀' hp).mp hb)
  have hy := hl hw h.vacuum (fun _ hx => h.fixed _ (narrower le_rfl ht hx)) hs.first
    hs.outer hc (ht.trans hs.last) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hB hh.2
  exact (he hw hy hh.1 hq).trans_eq (by ring)

def pairSlope (h l : Side) (n : ℕ) (C : Cutoff) (q c : ℝ) :=
  weightedSlope n C h.M h.E q c + weightedSlope n C l.M l.E q c

theorem doubled_current (hn : 8 ≤ n) :
    ∃ δ d A : ℝ, 0 < δ ∧ 0 < d ∧ 0 ≤ A ∧
      ∀ {a b B η h l}, SignedStep n a b B η h l → B ≤ δ →
      ∀ {C : Cutoff} {q : ℝ}, gain C q → ∀ c : ℝ, c = 0 ∨ c = b →
        pairSlope h l n C q c + (1+q)*topFlux h l n C a c 2 + d*C.μ*annularEnergy h l n a c ≤
        topFlux h l n C a c 1 + A*(η^2+B^4) := by
  obtain ⟨δ,d,A,hδ,hd,hA,ha⟩ := weighted_annulus hn
  obtain ⟨ρ,K,hρ,hK,hk⟩ := weighted_outer (n:=n) (by omega)
  refine ⟨min δ ρ,d,2*A+2*K,lt_min hδ hρ,hd,by positivity,?_⟩
  intro a b B η h l s hb C q hq c hc
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb
  have hz : 0 ≤ c := by rcases hc with rfl|rfl; exact le_rfl; exact s.band.zero.2
  have ht : c ≤ b := by rcases hc with rfl|rfl; exact s.band.zero.2; exact le_rfl
  have he := add_le_add (ha s.left.moving s.band s.pos h₁ hz ht hq)
    (ha s.right.moving s.band s.pos h₁ hz ht hq)
  rw [add_add_add_comm,doubled_gauss s.left.charts s.band C q c hc] at he
  have hp := hk s h₂ hq
  have hr := hk s.reverse h₂ hq
  unfold weightedNet at he
  unfold pairSlope topFlux annularEnergy Side.clock Side.mass
  linarith only [he,hp,hr,mul_nonneg hA (sq_nonneg η)]

end Vacuum.Geometry.Spin.Spherical.Launch
