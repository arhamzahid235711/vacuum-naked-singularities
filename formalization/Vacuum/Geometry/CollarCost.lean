module

public import Vacuum.Geometry.CollarCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The correction on the spatial collar. Its mixed estimate follows
from the signed geometry measurements. In particular one does not
need a pointwise top derivative bound on the null rotation. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M N : Lorentz} {E Y : Tetrad} {f : Vec → ℝ} {z : Slopes}
  {n : ℕ} {a b e B η : ℝ} {x : Vec}

def corrected (n : ℕ) (M : Lorentz) (E : Tetrad) :=
  weightedSum n (1/3) (correction M E)

theorem corrected_cont (h : Reserve M E n x) : ContinuousAt (corrected n M E) x := by
  have ht : ContinuousAt (mag (1/3)) x :=
    (((coord 0).continuous.continuousAt.div (coord 1).continuous.continuousAt h.patch_mem.2.ne').abs).rpow_const
      (Or.inr (by norm_num))
  exact ht.mul (sumSq_cont (h.P_reg.of_le (Nat.cast_le.mpr (Nat.le_succ n))))

theorem corrected_cut (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M E f z a b e B}, StepBudget n M E f z (RatioBand.strip a b) e B →
      SignedBand a b → ∀ t ∈ Icc a b, cutMass t (corrected n M E) ≤ D*B^4 := by
  obtain ⟨D,hD,hd⟩ := (correction_quadratic n).high.estimate
    (RatioBand.compact (-1) (1/3)) RatioBand.included
  refine ⟨D,hD,?_⟩
  intro M E f z a b e B h hs t ht
  have hm : Attains (RatioBand.strip a b) (corrected n M E) ((D*B^2)*B^2) := by
    apply (h.geom.scale (mul_nonneg hD (sq_nonneg B))).lower
    filter_upwards [h.regular] with x hx
    let p : Site n := ⟨M,E,x,hx.2.1,hx.2.2.trans h.small⟩
    have hg : 0 ≤ p.geom n := p.geom_nonneg n
    have hb : p.geom (low n) ≤ B^2 := hx.2.2
    have hh := mul_le_mul_of_nonneg_left (hd p (hs.full hx.1)) (mag_nonneg (1/3) p.x)
    rw [mul_left_comm,← mul_assoc (mag (1/3) p.x),← mag_add p.annular,add_neg_cancel,
      mag_zero,one_mul,mul_comm (p.geom n),← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hD) hg)
  have hu := attained_cut hs.strict ht (fun _ hx => corrected_cont (h.reserve hx)) hm
  exact hu.trans_eq (by ring)

def major (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  squareSum n M E x + 2 * corrected n M E x

theorem major_nonneg (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) : 0 ≤ major n M E x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sumSq_nonneg ..)
    (mul_nonneg (by norm_num) (weightedSum_nonneg ..))

theorem major_dominates (M : Lorentz) (E : Tetrad) (n : ℕ)
    (hx : Annular x) (ha : x 0/x 1 ≤ -(1/2)) : faceCost n M E x ≤ major n M E x := by
  apply add_le_add le_rfl
  have ht : 1/2 ≤ mag 1 x := by
    rw [mag,Real.rpow_one,abs_of_neg (show x 0 / x 1 < 0 by linarith)]
    linarith
  have hu := ht.trans (mag_anti hx (show 1/3 ≤ (1:ℝ) by norm_num))
  rw [corrected,weightedSum,← mul_assoc]
  exact le_mul_of_one_le_left (sumSq_nonneg ..) (by linarith)

theorem square_cont (h : SmoothPiece M E n (RatioBand.strip a b)) :
    ContinuousOn (squareSum n M E) (RatioBand.strip a b) := by
  unfold squareSum
  apply continuousOn_finsetSum
  exact fun i _ x hx => (sumSq_cont (h.slot_smooth i _ hx)).continuousWithinAt

theorem major_cont (h : SmoothPiece M E n (RatioBand.strip a b)) :
    ContinuousOn (major n M E) (RatioBand.strip a b) :=
  (square_cont h).add (continuousOn_const.mul
    (fun _ hx => (corrected_cont (h.reserve hx)).continuousWithinAt))

def Outer (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes) (a η : ℝ) :=
  ∀ w ∈ chartLabels, ∃ N Y δ, Collar n N Y δ η ∧ shiftMap f (atRatio a w) ∈ collar δ ∧
    TiltedAt M N E Y f z (atRatio a w)

theorem outer_price (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M E f z a b e B η}, StepBudget n M E f z (RatioBand.strip a b) e B →
      SignedBand a b → Outer n M E f z a η → η ≤ 1 →
      ∀ w ∈ chartLabels, squareSum n M E (atRatio a w) ≤
        A * (η^2 * (1+tiltSize n f z (atRatio a w))) := by
  obtain ⟨A,hA,ha⟩ := CollarPoint.total hn
  refine ⟨A,hA,?_⟩
  intro M E f z a b e B η h hs ho he w hw
  have hx := atRatio_mem (left_mem_Icc.mpr hs.strict.le) hw
  obtain ⟨N,Y,δ,hN,hy,ht⟩ := ho w hw
  exact ha ⟨M,E,N,Y,f,z,_,η,δ,he,hN,hs.full hx,hy,(h.chart _ hx).optical,ht,
    h.tilt_reserve _ hx,(h.tilt_point hs hx).trans h.small⟩

end Vacuum.Geometry.Spin.Spherical.Launch
