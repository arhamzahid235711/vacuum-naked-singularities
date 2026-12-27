module

public import Vacuum.Exterior.RoundDefect

/-!
Quantitative control at the caps and location of the middle zero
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

variable {S : Seed} {ε κ : ℝ} {P q : ℝ → ℝ}

namespace Defect
variable (h : Defect S ε κ P q)
include h

theorem polar {t : ℝ} (ht : |t| = 1) : q t < 0 := by
  have hb := h.cap ht.le (by linarith [width_pos S])
  have he := sq_pos_of_pos h.nonzero
  have hu := h.offset.2
  unfold level at hu
  linarith [h.error_small.2]

theorem beyond {t : ℝ} (ht : 1-4*width S ≤ t) (hu : t < 1) : 0 < P t := by
  have hp := width_pos S
  have hl := Latitude.narrow S h.narrow
  have he := sq_pos_of_pos h.nonzero
  have hlev : level ε κ + error S ε ≤ ε^2/32 := by
    linarith [h.offset.2,h.error_small.2]
  have hb : -4*κ + error S ε < 0 := by unfold level at hlev;linarith
  rcases le_total (1-width S) t with h₁|h₁
  · exact neg_neg_iff_pos.mp ((h.cap_end h₁ hu.le).trans_lt
      (mul_neg_of_neg_of_pos hb (sub_pos.mpr hu)))
  have h₂ := h.upper (by linarith) (by linarith) h₁
  have h₃ := h.cap_end le_rfl (by linarith)
  have h₄ := mul_le_mul hlev (show 1-t ≤ 4*width S by linarith)
    (sub_nonneg.mpr hu.le) (by positivity)
  unfold level at h₂ h₄
  linarith only [h₂,h₃,h₄,mul_pos he hp]

theorem increasing :
    StrictMonoOn P (Icc (-(1-4*width S)) (1-4*width S)) := by
  intro a ha b hb hab
  have hw := width_pos S
  obtain ⟨t,ht,he⟩ := h.segment (by linarith [ha.1] : -1 ≤ a) (by linarith [hb.2] : b ≤ 1) hab
  exact sub_pos.mp (he.symm ▸ mul_pos (h.central_positive (abs_le.mpr
    ⟨ha.1.trans ht.1.le,ht.2.le.trans hb.2⟩)) (sub_pos.mpr hab))

theorem root : ∃ z ∈ Ioo (-(1-4*width S)) (1-4*width S), P z = 0 := by
  let b := 1-4*width S
  have hb : 0 < b := by dsimp [b];linarith [Latitude.narrow S h.narrow]
  have hl : b < 1 := by dsimp [b];linarith [width_pos S]
  have hu : 0 < P b := h.beyond le_rfl hl
  have hv : P (-b) < 0 := neg_pos.mp (h.mirror.beyond le_rfl hl)
  have he : Icc (-b) b ⊆ Icc (-1) 1 := Icc_subset_Icc (neg_le_neg hl.le) hl.le
  obtain ⟨z,hz,hh⟩ := intermediate_value_Icc (by linarith : -b ≤ b) (h.cont.mono he)
    (show (0:ℝ) ∈ Icc (P (-b)) (P b) from ⟨hv.le,hu.le⟩)
  exact ⟨z,⟨hz.1.lt_of_ne (by intro e;rw [e,hh] at hv;exact lt_irrefl _ hv),
      hz.2.lt_of_ne (by intro e;rw [← e,hh] at hu;exact lt_irrefl _ hu)⟩,hh⟩


theorem root_sign {z : ℝ} (hz : |z| < 1-4*width S) (hz' : P z = 0)
    {t : ℝ} (ht : |t| < 1) (hne : t ≠ z) : 0 < (t-z)*P t := by
  obtain ⟨hz₁,hz₂⟩ := abs_lt.mp hz
  rcases lt_or_gt_of_ne hne with hh|hh
  · refine mul_pos_of_neg_of_neg (sub_neg.mpr hh) ?_
    rcases le_total (-(1-4*width S)) t with hl|hl
    · have hm := h.increasing (show t ∈ _ from ⟨hl,hh.le.trans hz₂.le⟩)
        (Ioo_subset_Icc_self (abs_lt.mp hz)) hh
      exact hm.trans_eq hz'
    exact neg_pos.mp (h.mirror.beyond (t := -t) (by linarith)
      (by linarith [(abs_lt.mp ht).1]) |>.trans_eq (by rw [neg_neg]))
  refine mul_pos (sub_pos.mpr hh) ?_
  rcases le_total t (1-4*width S) with hl|hl
  · exact hz'.symm.trans_lt (h.increasing (Ioo_subset_Icc_self (abs_lt.mp hz))
      (show t ∈ _ from ⟨hz₁.le.trans hh.le,hl⟩) hh)
  exact h.beyond hl (abs_lt.mp ht).2

theorem root_distance {z : ℝ} (hz : |z| < 1-4*width S) (hz' : P z = 0) :
    |z| ≤ 1/13 := by
  have hu := width_pos S
  have hδ := h.error_small.1
  have hd (u : ℝ) (hh : |u| < 1-4*width S) :
      13*error S ε ≤ q u := by linarith [h.centre hh.le,h.offset.1]
  rcases lt_trichotomy z 0 with h₀|h₀|h₀
  · obtain ⟨u,hh,he⟩ := h.segment (by linarith [(abs_lt.mp hz).1]) (by norm_num) h₀
    have ha := hd _ (by rw [abs_of_neg hh.2];linarith [(abs_lt.mp hz).1,hh.1])
    rw [hz',sub_zero] at he
    rw [abs_of_neg h₀]
    apply le_of_mul_le_mul_left _ hδ
    linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h₀.le), (abs_le.mp h.balance).2]
  · norm_num [h₀]
  obtain ⟨u,hh,he⟩ := h.segment (by norm_num) (by linarith [(abs_lt.mp hz).2]) h₀
  have ha := hd _ (by rw [abs_of_pos hh.1];exact hh.2.trans (abs_lt.mp hz).2)
  rw [hz'] at he
  rw [abs_of_pos h₀]
  apply le_of_mul_le_mul_left _ hδ
  linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h₀.le), (abs_le.mp h.balance).1]

end Defect
end Latitude
end Vacuum.Exterior
