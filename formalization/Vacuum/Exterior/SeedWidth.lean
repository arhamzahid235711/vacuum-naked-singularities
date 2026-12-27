module

public import Vacuum.Exterior.OutgoingAtlas
public import Vacuum.Fixed.CutoffExample
public import Vacuum.Analysis.SignedCoefficient

/-!
Height intervals of the actual angular cutoff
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

open Real

/-- Width in height of one cap on which the twist derivative vanishes. -/
def width (S : Seed) := 1 - cos S.γ

variable (S : Seed)

theorem width_pos : 0 < width S := by
  unfold width
  have h : S.γ ≤ π := by linarith [S.angle.2,pi_pos]
  exact sub_pos.mpr (by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl h S.angle.1)

theorem width_bound : width S ≤ S.γ^2/2 := by
  unfold width
  linarith [one_sub_sq_div_two_le_cos (x := S.γ)]

theorem narrow (h : S.γ ≤ 1/8) : width S ≤ 1/128 := by
  apply (width_bound S).trans
  nlinarith [S.angle.1]

theorem half (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    arccos t ∈ Icc (0:ℝ) (π/2) :=
  ⟨arccos_nonneg t,arccos_le_pi_div_two.mpr ht.1⟩

theorem height_formula (t : ℝ) (ht : |t| ≤ 1) :
    S.a t = S.a (-cos (arccos |t|)) := by
  rw [cos_arccos (by linarith [abs_nonneg t]) ht,S.cutoff.even]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,S.cutoff.even]

theorem range_cut {t : ℝ} (ht : |t| ≤ 1) : S.a t ∈ Icc (0:ℝ) 1 := by
  refine ⟨S.cutoff.nonneg t (abs_le.mp ht),?_⟩
  have h := half _ ⟨abs_nonneg t,ht⟩
  have hm := S.rising h (show π/2 ∈ Icc (0:ℝ) (π/2) by exact ⟨by positivity,le_rfl⟩) h.2
  rw [height_formula S t ht]
  simpa only [cos_pi_div_two,neg_zero,S.cutoff.equator] using hm

theorem caps {t : ℝ} (ht : |t| ≤ 1) (hc : 1-width S ≤ |t|) : S.a t = 0 := by
  have hu : cos S.γ ≤ |t| := by unfold width at hc; linarith
  have hl := arccos_le_arccos hu
  rw [arccos_cos S.angle.1.le (by linarith [S.angle.2,pi_pos])] at hl
  rw [height_formula S t ht]
  exact S.cap _ ⟨arccos_nonneg _,hl⟩

theorem plateau {t : ℝ} (ht : |t| ≤ 1-4*width S) : S.a t = 1 := by
  have h : |t| ≤ cos (2*S.γ) := by
    unfold width at ht
    rw [cos_two_mul]
    nlinarith [sq_nonneg (cos S.γ - 1)]
  have he := arccos_le_arccos h
  rw [arccos_cos (by linarith [S.angle.1]) (by linarith [S.angle.2,pi_pos])] at he
  have h' := h.trans (cos_le_one _)
  rw [height_formula S t h']
  exact S.middle _ ⟨he,(half _ ⟨abs_nonneg _,h'⟩).2⟩

end Latitude
end Vacuum.Exterior
