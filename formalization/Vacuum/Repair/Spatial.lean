module

public import Vacuum.Repair.OutputScale

/-!
# Repair of a punctured ball, spatial existence and all three scaled estimates
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

structure SpatialRepair (m : ℕ) (α d a L C : ℝ) (D R : Data) : Prop where
  smooth : R.Smooth
  symmetric : ∀ x, R.SymmAt x
  positive : ∀ x, R.positive x
  vacuum : ∀ x, ‖x‖ < L → R.VacuumAt x
  annular : ∀ r, a ≤ r → r < L/2 → ScaledPair m α C r annulus (R-Data.flat)
  core : ScaledPair m α C a (ball 0 2) (R-Data.flat)
  comparison : ∀ r, 4*a ≤ r → r < L/2 →
    ScaledPair m α (C*(a/r)^d) r annulus (R-D)

def spatialCost (m : ℕ) (α d : ℝ) : ℝ :=
  max (rescaleCost m 0) (rescaleCost m d) * repairCost m α d

lemma spatialCost_pos (m : ℕ) (α d : ℝ) : 0 < spatialCost m α d :=
  mul_pos ((rescaleCost_pos _ _).trans_le (le_max_left _ _)) (repairCost_pos _ _ _)

variable {m : ℕ} {a L ε d α r : ℝ} {D E R : Data}

lemma annulus_radius (ha : 0 < a) (hr : 0 < r) (z : Space) (hz : z ∈ annulus) :
    r ≤ 2 * radius a (r • z) := by
  have hh := hz.1
  rw [radius,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  nlinarith

lemma Data.EqNear.symm {x : Space} (h : D.EqNear E x) : E.EqNear D x :=
  ⟨fun i j => (h.g i j).symm,fun i j => (h.K i j).symm⟩

theorem WeightedRepair.outer (h : WeightedRepair m α d a L (repairCost m α d * ε) D R)
    (he : 0 ≤ ε) (hα : 0 < α) (hα' : α < 1) (hd : 0 < d)
    (hr : 4*a ≤ r) (hr' : r < L/2) :
    ScaledPair m α (spatialCost m α d * ε * (a/r)^d) r annulus (R-D) := by
  have ha := h.small.core
  have hr₀ : 0 < r := by linarith
  have hL : 0 < L := by linarith
  have hh := h.difference.rescaled ha hr₀ hd.le hα hα' (annulus_radius ha hr₀)
  have hx : ∀ z ∈ annulus, (R-D).EqNear (R-Data.fill a L D) (r • z) := by
    intro z hz
    have hx := hz.1
    have hy := hz.2
    apply Data.EqNear.symm
    apply Data.EqNear.sub
    apply Data.fill_eq ha hL <;>
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr₀] <;> nlinarith
  apply (hh.congr hx).mono
  rw [Real.div_rpow ha.le hr₀.le,Real.rpow_neg hr₀.le,div_eq_mul_inv]
  unfold spatialCost
  have hl : rescaleCost m d ≤ max (rescaleCost m 0) (rescaleCost m d) := le_max_right _ _
  have hn := repairCost_pos m α d
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

lemma WeightedRepair.scaled (h : WeightedRepair m α d a L (repairCost m α d * ε) D R)
    (he : 0 ≤ ε) (hα : 0 < α) (hα' : α < 1) (hr : 0 < r)
    {s : Set Space} (hs : ∀ z ∈ s, r ≤ 2 * radius a (r • z)) :
    ScaledPair m α (spatialCost m α d * ε) r s (R-Data.flat) := by
  have hh := h.small.small.rescaled h.small.core hr le_rfl hα hα' hs
  rw [neg_zero,Real.rpow_zero,mul_one] at hh
  apply hh.mono
  rw [spatialCost,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (repairCost_pos _ _ _).le he)

theorem Prepared.spatial (h : Prepared m α d a ε (Data.fill a L D) E)
    (hr : Raw m L ε D) (ha : 0 < a) (hL : a ≤ L)
    (hα : 0 < α) (hα' : α < 1) (hd : 0 < d) (hd' : d < 1)
    (hε : ε ≤ repairThreshold m α d) :
    SpatialRepair m α d a L (spatialCost m α d * ε) D
      (h.problem hr ha hL hα hα' hd hd' hε).repaired := by
  let P := h.problem hr ha hL hα hα' hd hd' hε
  have hh := h.solves hr ha hL hα hα' hd hd' hε
  refine ⟨hh.smooth,fun x => (h.symmetric x).add (Potential.york_symm P.solution x),
    P.positive,hh.vacuum,?_,?_,fun _ => hh.outer hr.size hα hα' hd⟩
  · intro r hr' _
    exact hh.scaled hr.size hα hα' (ha.trans_le hr') (annulus_radius ha (ha.trans_le hr'))
  exact hh.scaled hr.size hα hα' ha (fun z _ => by linarith [le_radius a (a • z)])

/-- Spatial assertion of the punctured ball lemma. The amplitude threshold and all
scaled constants are independent of a, the outer scale L, and the number of shells. -/
theorem Raw.repair (h : Raw m L ε D) (ha : 0 < a) (hL : a ≤ L)
    (hα : 0 < α) (hα' : α < 1) (hd : 0 < d) (hd' : d < 1)
    (hε : ε ≤ repairThreshold m α d) :
    ∃ R : Data, SpatialRepair m α d a L (spatialCost m α d * ε) D R := by
  obtain ⟨_,_,_,hh⟩ := h.prepare ha hL hα hα' hd.le
  exact ⟨_,hh.spatial h ha hL hα hα' hd hd' hε⟩

theorem spatial_repair (m : ℕ) (hα : 0 < α) (hα' : α < 1) (hd : 0 < d) (hd' : d < 1) :
    ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ L ε D, Raw m L ε D → ε ≤ ε₀ →
      ∀ a : ℝ, 0 < a → a ≤ L → ∃ R : Data, SpatialRepair m α d a L (C*ε) D R :=
  ⟨spatialCost m α d,spatialCost_pos _ _ _,repairThreshold m α d,repairThreshold_pos _ _ _,
    fun _ _ _ h hε _ ha hL => h.repair ha hL hα hα' hd hd' hε⟩

end Vacuum.Repair
