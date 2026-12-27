module

public import Vacuum.Geometry.MixedSlice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
UE-002 mixed pointwise estimate with precisely three spare derivatives.
The constants are independent of the distance to the moving front and
the width of the strip. No angular supremum is taken before integrating
the highest derivatives.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open MeasureTheory Filter Set Calc

variable {a b l r A : ℝ} {S : Set Vec} {x : Vec} {f : Scalar} {n k : ℕ}

theorem place_self (x : Vec) : place (x 0) (x 1) (angles x) = x := by
  funext i
  fin_cases i <;> rfl

theorem travel_self (hx : x 1 ∈ doubled) :
    travel (x 0/x 1) (angles x) (x 1) = x := by
  rw [travel,div_mul_cancel₀ _ (zero_lt_one.trans_le hx.1).ne',place_self]

theorem strip_fits {F : Vec → ℝ} {v : ℝ}
    (hs : RatioBand.strip a b ⊆ S)
    (hh : ∀ x ∈ RatioBand.strip a b, ContinuousAt F x) (hv : v ∈ doubled) :
    FitsCut S F (a*v) (b*v) v := by
  have hp := zero_lt_one.trans_le hv.1
  intro t ht z hz
  have hm := RatioBand.tile hv
    (show t/v ∈ Icc a b from ⟨(le_div_iff₀ hp).mpr ht.1,(div_le_iff₀ hp).mpr ht.2⟩) z hz
  exact ⟨hs hm,hh _ hm⟩

theorem mixed_pointwise (hs : MeasurableSet S) (h : Attains S (sumSq n f) A)
    (hS : RatioBand.strip a b ⊆ S) (hab : a < b)
    (hf : ∀ y ∈ RatioBand.strip a b, ContDiffAt ℝ n f y)
    (hk : k+3 ≤ n) (hx : x ∈ RatioBand.strip a b) :
    sumSq k f x ≤ slabCost k * A := by
  obtain ⟨hv,hr,h₂,h₃⟩ := RatioBand.strip_iff.mp hx
  obtain ⟨H,hi,hA,hh⟩ := mixed_cut hs h
  apply le_trans _ (mul_le_mul_of_nonneg_left hA (slabCost_nonneg k))
  rw [← travel_self hv]
  apply ratio_sobolev _ hk hv (square_point h₂ h₃) hi.integrableOn
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hh] with v hv' he
    have hp := zero_lt_one.trans_le hv'.1
    exact he (mul_lt_mul_of_pos_right hab hp)
      (strip_fits hS (fun y hy => sumSq_cont (hf y hy)) hv')
      ⟨mul_le_mul_of_nonneg_right hr.1 hp.le,mul_le_mul_of_nonneg_right hr.2 hp.le⟩
  intro v hv' z hz
  exact hf _ (RatioBand.tile hv' (a:=a) (b:=b)
    (by rw [mul_div_cancel_right₀ _ (zero_lt_one.trans_le hv'.1).ne']; exact hr) z hz)

theorem within_strip (h : Icc l r ⊆ Icc a b) :
    RatioBand.strip l r ⊆ RatioBand.strip a b := by
  intro y hy
  obtain ⟨hv,hs,h₂,h₃⟩ := RatioBand.strip_iff.mp hy
  exact RatioBand.strip_iff.mpr ⟨hv,h hs,h₂,h₃⟩

theorem away_interval {s : ℝ} (hab : a < b) (hs : s ∈ Icc a b) (hn : s ≠ 0) :
    ∃ l r, l < r ∧ s ∈ Icc l r ∧ Icc l r ⊆ Icc a b ∧ ∀ t ∈ Icc l r, t ≠ 0 := by
  rcases lt_or_gt_of_ne hn with h|h
  · refine ⟨a,min b (s/2),lt_min hab (by linarith [hs.1]),
      ⟨hs.1,le_min hs.2 (by linarith)⟩,Icc_subset_Icc le_rfl (min_le_left ..),?_⟩
    exact fun t ht => ((ht.2.trans (min_le_right ..)).trans_lt (by linarith : s/2 < 0)).ne
  refine ⟨max a (s/2),b,max_lt hab (by linarith [hs.2]),
    ⟨max_le hs.1 (by linarith),hs.2⟩,Icc_subset_Icc (le_max_left ..) le_rfl,?_⟩
  exact fun t ht => ((by linarith : 0 < s/2).trans_le ((le_max_right ..).trans ht.1)).ne'

theorem mixed_off (h : Attains (RatioBand.strip a b) (sumSq n f) A)
    (hab : a < b) (hf : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ContDiffAt ℝ n f y)
    (hk : k+3 ≤ n) (hx : x ∈ RatioBand.strip a b) (hn : x 0 ≠ 0) :
    sumSq k f x ≤ slabCost k * A := by
  obtain ⟨hv,hs,h₂,h₃⟩ := RatioBand.strip_iff.mp hx
  obtain ⟨l,r,hl,hr,ht,hu⟩ := away_interval hab hs
    (div_ne_zero hn (zero_lt_one.trans_le hv.1).ne')
  apply mixed_pointwise (RatioBand.compact a b).measurableSet h (within_strip ht) hl _ hk
    (RatioBand.strip_iff.mpr ⟨hv,hr,h₂,h₃⟩)
  intro y hy
  apply hf _ (within_strip ht hy)
  intro he
  apply hu _ (RatioBand.strip_iff.mp hy).2.1
  rw [he,zero_div]

end Vacuum.Geometry.Spin.Spherical.Round
