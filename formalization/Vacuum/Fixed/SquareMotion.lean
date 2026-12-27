module

public import Vacuum.Fixed.CanonicalInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single scalar motion measurement

The even quadrupole determines the squared height. Its order-k
difference supplies both the needed norm and the supremum motion.
The argument at zero uses reflection and the regular equatorial
quotient, so no lower bound on the distance to the equator occurs.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change

def SquareMotion (k : ℕ) (r : Relabel) (d : ℝ) :=
  Estimate k (fun t => backHeight r t^2-t^2) d

def motionScale := 1+4*chartBound 0

theorem motionScale_pos : 0 < motionScale := by
  unfold motionScale
  linarith [chartBound_nonneg 0]

variable {k : ℕ} {r : Relabel} {d : ℝ}

theorem SquareMotion.nonneg (h : SquareMotion k r d) : 0 ≤ d := Estimate.nonneg h

theorem SquareMotion.scale (h : SquareMotion k r d) : d ≤ motionScale*d := by
  apply le_mul_of_one_le_left h.nonneg
  unfold motionScale
  linarith [chartBound_nonneg 0]

theorem SquareMotion.motion (h : SquareMotion k r d) (hk : 6 ≤ k)
    (hr : MeridianMap r) (t : ℝ) (ht : t ∈ heights) :
    |backHeight r t-t| ≤ motionScale*d := by
  by_cases hz : t = 0
  · rw [hz,hr.zero,sub_zero,abs_zero]
    exact h.nonneg.trans h.scale
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  obtain ⟨g,hg,he⟩ := weak_equator (m := m) (by omega) h
  have hi := he t ht
  rw [hr.zero] at hi
  have hw : (backHeight r t-t)*(backHeight r t+t) = t^2*g t := by linarith
  have hs : |t| ≤ |backHeight r t+t| := by
    have h₀ : (0:ℝ) ∈ heights := by norm_num [heights]
    rcases lt_or_gt_of_ne hz with hn|hn
    · have hu := hr.increasing ht h₀ hn
      rw [hr.zero] at hu
      rw [abs_of_neg hn,abs_of_neg (by linarith : backHeight r t+t < 0)]
      linarith
    have hu := hr.increasing h₀ ht hn
    rw [hr.zero] at hu
    rw [abs_of_pos hn,abs_of_pos (by linarith : 0 < backHeight r t+t)]
    linarith
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  apply (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
  rw [← abs_mul,hw,abs_mul,abs_pow,sq,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht)).trans
  apply (hg.uniform (by omega) _ ht).trans
  unfold motionScale
  linarith only [h.nonneg]

theorem SquareMotion.axis (h : SquareMotion k r d) (hk : 6 ≤ k) (hr : MeridianMap r)
    (hs : motionScale*d ≤ 1) : ∃ a : Axis k, a.d = motionScale*d ∧ LeftInvOn a.F r.F heights :=
  ⟨⟨_,_,hs,hr.cont,hr.maps,hr.diff,hr.reflect,h.motion hk hr,Estimate.mono h h.scale⟩,
    rfl,hr.inverse.1⟩

theorem SquareMotion.equivalence (h : SquareMotion k r d) (hk : 15 ≤ k) (hr : MeridianMap r)
    (hs : motionScale*d ≤ 1) (ht : Tiny (k-2) (motionScale*d)) :
    ∃ e, ∃ a : Axis k, a.d ≤ motionScale*d ∧ InverseAt k a r e := by
  obtain ⟨a,ha,hl⟩ := h.axis (by omega) hr hs
  obtain ⟨e,he,_⟩ := a.equivalence hk (ha.symm ▸ ht) hr.regular hr.odd hr.north hl
  exact ⟨e,a,ha.le,he⟩

end Vacuum.Fixed.Zonal.Change
