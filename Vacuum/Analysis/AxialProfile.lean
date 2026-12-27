module

public import Vacuum.Analysis.AxialMetric
public import Mathlib.Topology.Order.Compact

/-!
# Choosing both constants in the angular metric

The parameter space can index one sphere or a compact family of
profiles together with height. The location of the intermediate
stationary circle can vary with the profile.
-/

@[expose] public section
noncomputable section
open Set

namespace Vacuum.Axial

variable {I : Type*} [TopologicalSpace I] [T2Space I] {S : Set I} {δ : ℝ}

theorem compact_weight {g f : I → ℝ} (hs : IsCompact S)
    (hg : ContinuousOn g S) (hf : ContinuousOn f S)
    (hn : ∀ i ∈ S, 0 ≤ g i) (hz : ∀ i ∈ S, g i = 0 → f i < δ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ i ∈ S, f i ≤ δ + Λ * g i := by
  let K := {i | i ∈ S ∧ δ ≤ f i}
  have hb : K ⊆ S := fun _ h => h.1
  have hK : IsCompact K :=
    hs.of_isClosed_subset (hs.isClosed.isClosed_le continuousOn_const hf) hb
  have hp (i : I) (hi : i ∈ K) : 0 < g i :=
    (hn i hi.1).lt_of_ne (fun h => (hz i hi.1 h.symm).not_ge hi.2)
  have hc : ContinuousOn (fun i => (f i - δ)/g i) K :=
    ((hf.mono hb).sub continuousOn_const).div (hg.mono hb) (fun i hi => (hp i hi).ne')
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc
  refine ⟨max M 0, le_max_right .., fun i hi => ?_⟩
  by_cases hm : δ ≤ f i
  · have hu : i ∈ K := ⟨hi,hm⟩
    have h := (div_le_iff₀ (hp i hu)).mp
      ((hM (mem_image_of_mem _ hu)).trans (le_max_left M 0))
    linarith
  · exact le_trans (le_of_not_ge hm)
      (le_add_of_nonneg_right (mul_nonneg (le_max_right ..) (hn i hi)))

structure Shape (J : Jet) (δ z x : ℝ) : Prop where
  height : |x| ≤ 1
  middle : |z| < 1
  zero : x = z → J.p = 0
  sign : x ≠ z → 0 < (x-z)*J.p
  slope : x = z → radius x * J.dp < δ

variable {J : Jet} {z x : ℝ}

theorem Shape.nonnegative (h : Shape J δ z x) : 0 ≤ weightRate 1 z x J.p := by
  have hr : 0 ≤ radius x := by
    unfold radius
    obtain ⟨h₁,h₂⟩ := abs_le.mp h.height
    nlinarith
  have hp : 0 ≤ (x-z)*J.p := by
    by_cases hz : x = z
    · simp [hz]
    · exact (h.sign hz).le
  unfold weightRate
  exact mul_nonneg (by linarith) hr

theorem Shape.stationary (h : Shape J δ z x) (hδ : 0 < δ)
    (hz : weightRate 1 z x J.p = 0) :
    radius x*J.dp-x*J.p < δ ∧ -x*J.p < δ := by
  by_cases he : x = z
  · rw [h.zero he,mul_zero,sub_zero,mul_zero]
    exact ⟨h.slope he,hδ⟩
  have hp := h.sign he
  have hr : radius x = 0 := (mul_eq_zero.mp hz).resolve_left (by linarith)
  have hr' : x = 1 ∨ x = -1 := by
    rw [radius] at hr
    exact (mul_eq_zero.mp (show (x-1)*(x+1) = 0 by nlinarith)).imp
      (by intro; linarith) (by intro; linarith)
  have hq : 0 < x * J.p := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h.middle
    rcases hr' with rfl|rfl
    · have hp' := pos_of_mul_pos_right hp (show 0 ≤ 1-z by linarith)
      linarith
    · have hp' := neg_of_mul_pos_right hp (show -1-z ≤ 0 by linarith)
      linarith
  rw [hr]
  constructor <;> linarith

theorem choose_metric {P : I → Jet} {z x : I → ℝ}
    (hs : IsCompact S) (hδ : 0 < δ)
    (hx : ContinuousOn x S) (hz : ContinuousOn z S)
    (hp : ContinuousOn (fun i => (P i).p) S)
    (hp' : ContinuousOn (fun i => (P i).dp) S)
    (hh' : ContinuousOn (fun i => (P i).dh) S)
    (h : ∀ i ∈ S, Shape (P i) δ (z i) (x i)) :
    ∃ L Λ : ℝ, 0 ≤ L ∧ 0 ≤ Λ ∧ ∀ i ∈ S, Admissible (P i) δ L Λ (z i) (x i) := by
  let g := fun i => weightRate 1 (z i) (x i) (P i).p
  have hr : ContinuousOn (fun i => radius (x i)) S := continuousOn_const.sub (hx.pow 2)
  have hg : ContinuousOn g S :=
    (((continuousOn_const.mul (hx.sub hz)).mul hp).mul hr)
  have hn (i : I) (hi : i ∈ S) : 0 ≤ g i := (h i hi).nonnegative
  obtain ⟨M,hM,h₁⟩ := compact_weight hs hg ((hr.mul hp').sub (hx.mul hp)) hn
    (fun i hi h₀ => ((h i hi).stationary hδ h₀).1)
  obtain ⟨N,hN,h₂⟩ := compact_weight hs hg (hx.neg.mul hp) hn
    (fun i hi h₀ => ((h i hi).stationary hδ h₀).2)
  obtain ⟨Q,hQ⟩ := hs.bddAbove_image (hh'.pow 2)
  let L := max Q 0/δ^2
  let Λ := max M N
  have hΛ : 0 ≤ Λ := le_max_of_le_left hM
  refine ⟨L,Λ,div_nonneg (le_max_right ..) (sq_nonneg _),hΛ,fun i hi => ?_⟩
  have he : weightRate Λ (z i) (x i) (P i).p = Λ*g i := by unfold g weightRate; ring
  constructor
  · rw [he]
    exact mul_nonneg hΛ (hn i hi)
  · rw [he]
    exact (h₁ i hi).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left M N) (hn i hi)))
  · rw [he]
    exact (h₂ i hi).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right M N) (hn i hi)))
  · unfold L
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hδ).ne']
    exact (hQ (mem_image_of_mem _ hi)).trans (le_max_left ..)

end Vacuum.Axial
