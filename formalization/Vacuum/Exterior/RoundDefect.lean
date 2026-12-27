module

public import Vacuum.Exterior.SeedWidth

/-!
A scalar test for meridional drift without differentiating the remainder
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

/-- P is the meridional component Bᵗ, with t = −cos θ, and q = div_round B.
At a pole q is the continuous angular limit. The error here is an absolute
value bound, allowing a rotational component and a displaced middle zero. -/
def error (S : Seed) (ε : ℝ) := ε^2 * width S / 32

def level (ε κ : ℝ) := ε^2/2 - 4*κ

structure Defect (S : Seed) (ε κ : ℝ) (P q : ℝ → ℝ) : Prop where
  narrow : S.γ ≤ 1/8
  nonzero : 0 < ε
  cont : ContinuousOn P (Icc (-1:ℝ) 1)
  left : P (-1) = 0
  right : P 1 = 0
  diff : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt P (q t) t
  defect : ∀ t, |t| ≤ 1 → |q t - (ε^2 * (S.a t)^2/2 - 4*κ)| ≤ error S ε

variable {S : Seed} {ε κ : ℝ} {P q : ℝ → ℝ}

namespace Defect
variable (h : Defect S ε κ P q)
include h

theorem mirror : Defect S ε κ (fun t => -P (-t)) (fun t => q (-t)) := by
  have hi : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨h.narrow,h.nonzero,(h.cont.comp continuous_neg.continuousOn hi).neg,
    by simp [h.right],by simp [h.left],?_,?_⟩
  · intro t ht
    have hd := (h.diff (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).comp t
      (hasDerivAt_id' t).neg
    simpa only [mul_neg,mul_one,neg_neg] using! hd.neg
  intro t ht
  simpa only [S.cutoff.even] using h.defect (-t) (by rwa [abs_neg])

theorem balance : |P 0| ≤ error S ε := by
  let F := fun t => P t + P (-t)
  let G := fun t => q t - q (-t)
  have hf : ContinuousOn F (Icc 0 1) := by
    apply (h.cont.mono (Icc_subset_Icc_left (by norm_num))).add
    exact h.cont.comp continuous_neg.continuousOn fun _ ht =>
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hd : ∀ t ∈ Ioo 0 1, HasDerivAt F (G t) t := by
    intro t ht
    have ht' : t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
    simpa only [sub_eq_add_neg,neg_neg] using! (h.diff t ht').fun_sub (h.mirror.diff t ht')
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one hf hd
  have hi : |t| ≤ 1 := by rw [abs_of_pos ht.1];exact ht.2.le
  have hu := abs_le.mp (h.defect t hi)
  have hv := abs_le.mp (h.mirror.defect t hi)
  simp only [F,G,h.left,h.right,neg_zero,sub_zero,div_one] at he
  rw [abs_le]
  constructor <;> linarith

theorem segment {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ t ∈ Ioo a b, P b - P a = q t * (b-a) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope P q hab
    (h.cont.mono (Icc_subset_Icc ha hb))
    (fun y hy => h.diff y ⟨ha.trans_lt hy.1,hy.2.trans_le hb⟩)
  exact ⟨t,ht,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩


theorem strip {t : ℝ} (ht : |t| ≤ 1) :
    -4*κ - error S ε ≤ q t ∧ q t ≤ level ε κ + error S ε := by
  have h' := abs_le.mp (h.defect _ ht)
  have ha := range_cut S ht
  have hh := mul_le_mul_of_nonneg_left
    (show (S.a t)^2 ≤ 1 by nlinarith [ha.1,ha.2]) (sq_nonneg ε)
  unfold level
  constructor <;> linarith [show 0 ≤ ε^2 * S.a t ^2 by positivity]

theorem cap {t : ℝ} (ht : |t| ≤ 1) (hc : 1-width S ≤ |t|) : q t ≤ -4*κ + error S ε := by
  have hh := (abs_le.mp (h.defect _ ht)).2
  rw [caps S ht hc] at hh
  linarith

theorem centre {t : ℝ} (ht : |t| ≤ 1-4*width S) :
    level ε κ - error S ε ≤ q t := by
  have hh := (abs_le.mp (h.defect t (by linarith [width_pos S]))).1
  rw [plateau S ht] at hh
  unfold level
  linarith

theorem upper {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    P b - P a ≤ (level ε κ + error S ε) * (b-a) := by
  rcases hab.eq_or_lt with rfl|hl
  · simp
  obtain ⟨t,ht,he⟩ := h.segment (by linarith : -1 ≤ a) hb hl
  rw [he]
  exact mul_le_mul_of_nonneg_right (h.strip (abs_le.mpr
    ⟨by linarith [ht.1],ht.2.le.trans hb⟩)).2 (sub_nonneg.mpr hab)

theorem cap_end {t : ℝ} (ht : 1-width S ≤ t) (hu : t ≤ 1) :
    -P t ≤ (-4*κ + error S ε)*(1-t) := by
  rcases hu.eq_or_lt with rfl|hl
  · simp [h.right]
  have hp : 0 ≤ t := by linarith [Latitude.narrow S h.narrow]
  obtain ⟨u,hu,he⟩ := h.segment (by linarith : -1 ≤ t) le_rfl hl
  rw [h.right,zero_sub] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right (h.cap (abs_le.mpr
    ⟨by linarith [hu.1],hu.2.le⟩) (ht.trans (hu.1.le.trans (le_abs_self u)))) (sub_nonneg.mpr hl.le)


theorem offset : 14*error S ε ≤ level ε κ ∧ level ε κ ≤ 66*error S ε := by
  have hp := width_pos S
  have hs := Latitude.narrow S h.narrow
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.balance
  constructor
  · have hb := h.upper le_rfl (by linarith : 1-width S ≤ 1) (by linarith)
    have hc := h.cap_end le_rfl (by linarith)
    unfold level error at *
    linarith only [hb,hc,h₂]
  let a := 1 - 4*width S
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : a < 1 := by dsimp [a]; linarith
  obtain ⟨u,hu,he⟩ := h.segment (by norm_num : (-1:ℝ) ≤ 0) hb.le ha
  obtain ⟨v,hv,hf⟩ := h.segment (by linarith : (-1:ℝ) ≤ a) le_rfl hb
  have hg := mul_le_mul_of_nonneg_right
    (h.centre (t := u) (by rw [abs_of_pos hu.1];exact hu.2.le)) (sub_nonneg.mpr ha.le)
  have hi := mul_le_mul_of_nonneg_right (h.strip (abs_le.mpr
    ⟨by linarith [hv.1],hv.2.le⟩)).1 (sub_nonneg.mpr hb.le)
  rw [h.right] at hf
  unfold a level error at *
  linarith only [he,hf,hg,hi,h₁]

theorem error_small : 0 < error S ε ∧ error S ε ≤ ε^2 / 4096 := by
  have he := h.nonzero
  have hw := width_pos S
  unfold error
  have hm := mul_le_mul_of_nonneg_left (Latitude.narrow S h.narrow) (sq_nonneg ε)
  exact ⟨by positivity,by linarith⟩

theorem rate {t : ℝ} (ht : |t| ≤ 1) : q t ≤ ε^2 / 32 := by
  linarith [(h.strip ht).2,h.offset.2,h.error_small.2,sq_nonneg ε]

theorem central_positive {t : ℝ} (ht : |t| ≤ 1-4*width S) : 0 < q t := by
  linarith [h.centre ht,h.offset.1,h.error_small.1]


theorem slope {β t : ℝ} (hb : S.γ^2 ≤ β/8) (ht : |t| ≤ 1) : q t < β*ε^2/4 := by
  have he := h.error_small.1
  have hw : width S ≤ β/16 := by linarith [width_bound S]
  have ha := mul_le_mul_of_nonneg_left hw (sq_nonneg ε)
  have hu := h.offset.2
  have hq := (h.strip ht).2
  unfold error at *
  linarith only [he,ha,hu,hq]

/-- This controls the physical divergence D, allowing a second
error from the change of area density. -/
theorem signs {t D : ℝ} (ht : |t| ≤ 1) (hd : |D - q t| ≤ ε^2/64) :
    0 < κ ∧ κ ≤ ε^2/8 ∧ D/2 - 2*κ ≤ -ε^2/5 := by
  have he := sq_pos_of_pos h.nonzero
  have hh := h.offset
  have hw := h.error_small
  have hi := h.rate ht
  unfold level at hh
  have hd' := (abs_le.mp hd).2
  constructor
  · linarith
  constructor <;> linarith

end Defect
end Latitude
end Vacuum.Exterior
