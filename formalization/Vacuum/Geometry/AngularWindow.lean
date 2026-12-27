module

public import Vacuum.Geometry.UnitMeasure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
The auxiliary angular extension in the localized Gauss identity and
the exact recovering unit strip. The two signs have disjoint interiors
and their physical divergence integrals add without a trace measure.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Set Filter

def base (s : ℝ) : Vec := ![s,1,-2,-2]
def top (s : ℝ) : Vec := ![s,2,2,2]
def window (a b : ℝ) := Wedge.ratio.strip (base a) (top b)

variable {a b c d : ℝ} {x : Vec} {M : Lorentz} {E : Tetrad} {n : ℕ}

theorem window_range (h : a ≤ b) : Wedge.ratio.Range (base a) (top b) := by
  constructor
  · intro i; fin_cases i <;> simp [base,top,h]
  intro v hv
  have he : 1 < v := hv.1
  simp [Wedge.ratio]
  linarith

theorem window_iff :
    x ∈ window a b ↔ x 1 ∈ doubled ∧ x 0/x 1 ∈ Icc a b ∧
      x 2 ∈ Icc (-2:ℝ) 2 ∧ x 3 ∈ Icc (-2:ℝ) 2 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hp : 0 < y 1 := zero_lt_one.trans_le (show (1:ℝ) ≤ y 1 from hy.1 1)
    rw [Wedge.map_one,Wedge.map_zero,RatioBand.width,mul_div_cancel_right₀ _ hp.ne']
    exact ⟨⟨hy.1 1,hy.2 1⟩,⟨hy.1 0,hy.2 0⟩,⟨hy.1 2,hy.2 2⟩,⟨hy.1 3,hy.2 3⟩⟩
  rintro ⟨hv,hs,h₂,h₃⟩
  let y : Vec := ![x 0/x 1,x 1,x 2,x 3]
  have hp := (zero_lt_one.trans_le hv.1).ne'
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · intro i; fin_cases i
    · exact hs.1
    · exact hv.1
    · exact h₂.1
    · exact h₃.1
  · intro i; fin_cases i
    · exact hs.2
    · exact hv.2
    · exact h₂.2
    · exact h₃.2
  funext i; fin_cases i
  · exact (congrArg ((y 0) * ·) (RatioBand.width y)).trans (div_mul_cancel₀ _ hp)
  · rfl
  · rfl
  · rfl

theorem window_mono (ha : a ≤ c) (hb : d ≤ b) : window c d ⊆ window a b := by
  intro x hx
  obtain ⟨hv,hs,ht⟩ := window_iff.mp hx
  exact window_iff.mpr ⟨hv,Icc_subset_Icc ha hb hs,ht⟩

theorem window_square (a b : ℝ) : unitSquare ∩ window a b = RatioBand.strip a b := by
  ext x
  rw [mem_inter_iff,window_iff,RatioBand.strip_iff]
  constructor
  · rintro ⟨h,ht,hs,-⟩
    exact ⟨ht,hs,⟨h.1 0,h.2 0⟩,⟨h.1 1,h.2 1⟩⟩
  rintro ⟨ht,hs,h₂,h₃⟩
  have he : Icc (-1:ℝ) 1 ⊆ Icc (-2:ℝ) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  exact ⟨square_point h₂ h₃,ht,hs,he h₂,he h₃⟩

theorem window_volume (M : Lorentz) (a b : ℝ) :
    (M.volumeOn (window a b)).restrict unitSquare = M.volumeOn (RatioBand.strip a b) := by
  rw [Lorentz.volumeOn,restrict_withDensity unitSquare_measurable,
    Measure.restrict_restrict unitSquare_measurable,window_square]
  rfl

theorem window_match (M : Lorentz) (X : Vec → Vec) (a b : ℝ) :
    Lorentz.FrontMatch M M X X (base a) (top 0) (base 0) (top b) := by
  refine ⟨rfl,rfl,?_,?_,fun _ _ => rfl⟩ <;> funext i <;> fin_cases i <;> rfl

theorem strip_union (ha : a ≤ 0) (hb : 0 ≤ b) :
    RatioBand.strip a b = RatioBand.strip a 0 ∪ RatioBand.strip 0 b := by
  refine Subset.antisymm ?_ (RatioBand.front ha hb)
  intro x hx
  obtain ⟨hv,hs,ht⟩ := RatioBand.strip_iff.mp hx
  rcases le_total (x 0/x 1) 0 with hu|hu
  · exact .inl (RatioBand.strip_iff.mpr ⟨hv,⟨hs.1,hu⟩,ht⟩)
  exact .inr (RatioBand.strip_iff.mpr ⟨hv,⟨hu,hs.2⟩,ht⟩)

theorem strip_disjoint (a b : ℝ) :
    AEDisjoint volume (RatioBand.strip a 0) (RatioBand.strip 0 b) := by
  change volume (RatioBand.strip a 0 ∩ RatioBand.strip 0 b) = 0
  apply measure_mono_null _ (ae_iff.mp (Wedge.away 0 0))
  intro x h hx
  obtain ⟨hv,hs,_⟩ := RatioBand.strip_iff.mp h.1
  have ht := (RatioBand.strip_iff.mp h.2).2.1
  exact (div_ne_zero hx (zero_lt_one.trans_le hv.1).ne') (le_antisymm hs.2 ht.1)

theorem blended_volume (ha : a ≤ 0) (hb : 0 ≤ b) (M : Lorentz) :
    blended (M.volumeOn (RatioBand.strip a b)) =
    blended (M.volumeOn (RatioBand.strip a 0)) + blended (M.volumeOn (RatioBand.strip 0 b)) := by
  rw [strip_union ha hb,Lorentz.volumeOn,Measure.restrict_union₀ (strip_disjoint a b)
    (RatioBand.compact _ _).measurableSet.nullMeasurableSet,withDensity_add_measure]
  unfold blended portion extra Lorentz.volumeOn
  rw [withDensity_add_measure,withDensity_add_measure]
  abel

end Vacuum.Geometry.Spin.Spherical.Round
