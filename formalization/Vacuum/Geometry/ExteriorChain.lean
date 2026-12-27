module

public import Vacuum.Geometry.GeometricChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform exterior energy and trace control along the shifted front,
independent of the number of shells. The recurrence uses the exact
physical seam and a strictly damped future flux. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

structure ExteriorGain (n : ℕ) (C : Cutoff) (c A : ℝ) (h l : Side) : Prop where
  input : topFlux h l n C (-c) 0 1 ≤ A
  output : topFlux h l n C (-c) 0 2 ≤ A
  energy : annularEnergy h l n (-c) 0 ≤ A
  charge : h.normal n + l.normal n ≤ A

variable {n : ℕ} {C : Cutoff} {c A : ℝ} {h l : Side}

theorem ExteriorGain.traces (hg : ExteriorGain n C c A h l) :
    Front.amount n (fun x => W h.M h.E x 3) ≤ A ∧
    Front.amount n (fun x => W h.M h.E x 4) ≤ A := by
  have he : normalMass n h.M h.E ≤ A :=
    (le_add_of_nonneg_right (normalMass_nonneg ..)).trans hg.charge
  exact ⟨(le_add_of_nonneg_right (Front.amount_nonneg ..)).trans he,
    (le_add_of_nonneg_left (Front.amount_nonneg ..)).trans he⟩

theorem exterior_chain (hn : 8 ≤ n) (C : Cutoff) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {N c B η H J}, GeometricChain n N c B η H J →
      η ≤ δ → B ≤ δ → ∀ i ≤ N, ExteriorGain n C c (L*(η^2+B^4)) (H i) (J i) := by
  obtain ⟨δ,u,d,A,hδ,hu,hd,hA,ha⟩ := negative_current hn
  obtain ⟨ρ,K,hρ,hK,hk⟩ := first_top n
  let q := C.μ/4096
  have hp : 0 < C.μ := C.size.1
  have hq : 0 < q := by unfold q; positivity
  have hg : gain C q := ⟨hq.le,le_rfl⟩
  let D := K + A/q
  have hD : 0 ≤ D := by unfold D; positivity
  have h₀ : A ≤ q*D := by
    unfold D
    rw [mul_add,mul_div_cancel₀ _ hq.ne']
    exact le_add_of_nonneg_left (mul_nonneg hq.le hK)
  let L := D + (D+A)/u + (D+A)/(d*C.μ)
  have h₁ : D ≤ L := by
    unfold L
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨min δ ρ,L,lt_min hδ hρ,hD.trans h₁,?_⟩
  intro N c B η H J g he hb
  let X := η^2+B^4
  have hX : 0 ≤ X := by unfold X; positivity
  have h₂ := mul_le_mul_of_nonneg_right h₁ hX
  have hl : -c ≤ 0 := (g.step 0 (Nat.zero_le _)).band.zero.1
  have ht : (0:ℝ) ≤ 1/5 := by norm_num
  have hw : (1:ℝ) ∈ doubled := left_mem_Icc.mpr (by norm_num)
  have hv : (2:ℝ) ∈ doubled := right_mem_Icc.mpr (by norm_num)
  have hz (i : ℕ) (hi : i ≤ N) := ha (g.step i hi) (hb.trans (min_le_left ..)) hg
  have hmass (i : ℕ) (hi : i ≤ N) :=
    mul_nonneg (mul_nonneg hd.le hp.le) ((g.step i hi).volume_pos ht)
  have hfront (i : ℕ) : 0 ≤ u*((H i).normal n + (J i).normal n) :=
    mul_nonneg hu.le (add_nonneg (normalMass_nonneg ..) (normalMass_nonneg ..))
  have hin (i : ℕ) (hi : i ≤ N) :
      topFlux (H i) (J i) n C (-c) 0 1 ≤ D*X ∧ topFlux (H i) (J i) n C (-c) 0 2 ≤ D*X := by
    induction i with
    | zero =>
      have hh := hk g (he.trans (min_le_right ..)) C hl ht
      have h₃ : K*η^2 ≤ D*X := mul_le_mul (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity)) (sq_nonneg _) hD
      exact ⟨(hh 1 hw).trans h₃,(hh 2 hv).trans h₃⟩
    | succ i ih =>
      have hy := (g.flux hi ht C).trans_le (ih (Nat.le_of_succ_le hi)).2
      refine ⟨hy,?_⟩
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+q)
      change _ ≤ (1+q)*(D*(η^2+B^4))
      unfold X at hy
      have hh := mul_le_mul_of_nonneg_right h₀ hX
      unfold X at hh
      linarith only [hz _ hi,hmass _ hi,hfront (i+1),hy,hh]
  intro i hi
  obtain ⟨ha',hb'⟩ := hin i hi
  have hy := mul_nonneg (show 0 ≤ 1+q by positivity) (g.scale_pos i hi C hl ht hv)
  have hh : u*((H i).normal n + (J i).normal n) +
      d*C.μ*annularEnergy (H i) (J i) n (-c) 0 ≤ (D+A)*X := by
    unfold X at *
    linarith only [ha',hy,hz i hi]
  refine ⟨ha'.trans h₂,hb'.trans h₂,?_,?_⟩
  · have he' := (le_add_of_nonneg_left (hfront i)).trans hh
    have hm : (D+A)/(d*C.μ) ≤ L := le_add_of_nonneg_left (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right hm hX)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact he'
  have he' := (le_add_of_nonneg_right (hmass i hi)).trans hh
  have hm : (D+A)/u ≤ L :=
    (le_add_of_nonneg_left hD).trans (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right hm hX)
  rw [div_mul_eq_mul_div,le_div_iff₀ hu,mul_comm]
  exact he'

end Vacuum.Geometry.Spin.Spherical.Launch
