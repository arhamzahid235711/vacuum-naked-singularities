module

public import Vacuum.Geometry.DoubledFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Timelike margin on the outer hyperplane s=a, after the
v-dependent gauge corrections. The future ratio face at positive s
will instead be paired with the central computation. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

variable {M N : Lorentz} {E F : Tetrad} {a b q : ℝ} {n : ℕ}
  {C : Cutoff} {x : Vec} {w : RayLabels}

theorem outer_margin (hc : NormalizedAt M E x) (hp : GeometrySmall n M E x (1/32))
    (ha : a ≤ -(1/2)) (C : Cutoff) (m : ℕ) :
    1/4 * hierarchyMass m C M E x ≤ sloped a (hierarchy m C M E x) := by
  have hb (j : Slot) (hj : j ≠ 0) : |E j x 0| ≤ 1/16 := by
    have hv := (hp.shift j hj).trans
      (mul_le_mul_of_nonneg_left hc.magnitude (by norm_num : (0:ℝ) ≤ 2*(1/32)))
    norm_num [D] at hv ⊢
    exact hv
  obtain ⟨h₁,h₂,h₃⟩ := hc.v_coordinates
  have ht := abs_le.mp (hb 1 (by decide))
  have hu := sq_le_sq.mpr ((hb 2 (by decide)).trans (le_abs_self _))
  have hv := sq_le_sq.mpr ((hb 3 (by decide)).trans (le_abs_self _))
  apply hierarchy_lower hc C m
  all_goals simp [sloped,hc.incoming,h₁,h₂,h₃]; linarith

theorem slope_outer (hc : NormalizedAt M E x) (hp : GeometrySmall n M E x (1/32))
    (ha : a ≤ -(1/2)) (C : Cutoff) (m : ℕ) :
    0 ≤ M.volumeDensity x * sloped a (hierarchy m C M E x) := by
  have hh : 0 ≤ hierarchyMass m C M E x := by
    apply Finset.sum_nonneg
    intro I _
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (Calc.clock_nonneg hc C i)
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  exact mul_nonneg (M.volume_pos hc.here.inside).le
    ((mul_nonneg (by norm_num) hh).trans (outer_margin hc hp ha C m))

theorem outer_wide (hn : 6 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a b B η h l}, SignedStep n a b B η h l →
      B ≤ δ → ∀ C : Cutoff, ∀ w ∈ wide, 0 ≤ faceValue n C h.M h.E (sloped a) (atRatio a w) := by
  obtain ⟨δ,hδ,hd⟩ := small_geometry hn
  obtain ⟨D,hD,hj⟩ := collar_jacobian
  refine ⟨δ,hδ,?_⟩
  intro a b B η h l s hB C w hw
  have he : a ≠ 0 := by linarith only [s.band.outer]
  have hu : atRatio a w 0 ≠ 0 := mul_ne_zero he (zero_lt_one.trans_le hw.1.1).ne'
  have ht : axialCovector (-sloped a) :=
    fun x hx y => congrArg Neg.neg (axial_slope a x hx y)
  have hi := wide_at (left_mem_Icc.mpr s.band.strict.le) hw
  have hg := cover_bound ht hD hj s.left.charts s.band.first s.band.last C (A:=0) le_rfl hi
  have hneg (y : Vec) : (-sloped a) y = -(sloped a y) := rfl
  simp only [hneg,mul_neg,neg_nonpos,mul_zero] at hg
  apply hg
  · intro hs
    have hy := (window_square _ _).subset ⟨hs,hi⟩
    have hm := s.left.moving
    exact slope_outer (hm.chart _ hy) (hd hm.toRayBudget s.band s.pos hB _ hy hu)
      s.band.outer C n
  intro hy
  have hm := s.right.moving
  exact slope_outer (hm.chart _ hy) (hd hm.toRayBudget s.band s.pos hB _ hy
    (by rwa [change_u])) s.band.outer C n

theorem slope_compare (h : Window n M N E F a b) {t : ℝ}
    (ht : t ∈ Icc a b) (hg : gain C q)
    (hp : ∀ w ∈ wide, 0 ≤ faceValue n C M E (sloped t) (atRatio t w)) :
    signedFlux n C M E t ≤ weightedSlope n C M E q t ∧
      weightedSlope n C M E q t ≤ 2*signedFlux n C M E t := by
  have hc := window_cont h C (sloped t) ht
  have hd : Continuous (fun w : RayLabels => slopeWeight q w.1) :=
    continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_const))
  have hi : IntegrableOn _ wide volume := hc.integrableOn_compact wide_compact
  have hj : IntegrableOn _ wide volume := (hd.continuousOn.mul hc).integrableOn_compact wide_compact
  refine ⟨setIntegral_mono_on hi hj wide_compact.measurableSet
    (fun w hw => le_mul_of_one_le_left (hp _ hw) (hg.range hw.1).1),?_⟩
  unfold signedFlux
  rw [← integral_const_mul]
  exact setIntegral_mono_on hj (hi.const_mul 2) wide_compact.measurableSet
    (fun w hw => mul_le_mul_of_nonneg_right (hg.range hw.1).2 (hp _ hw))

theorem weighted_outer (hn : 6 ≤ n) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {a b B η h l}, SignedStep n a b B η h l →
      B ≤ δ → ∀ {C : Cutoff} {q : ℝ}, gain C q →
        weightedSlope n C h.M h.E q a ≤ K*(η^2+B^4) := by
  obtain ⟨δ,hδ,hd⟩ := outer_wide hn
  obtain ⟨ρ,K,hρ,hK,hk⟩ := outer_flux hn
  refine ⟨min δ ρ,2*K,lt_min hδ hρ,by positivity,?_⟩
  intro a b B η h l s hB C q hg
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hB
  have he := hk s.left.moving.toStepBudget s.right.moving.toStepBudget s.band s.left.charts
    s.left.collar s.right.collar s.small s.pos h₂ C b
  rw [signed_face] at he
  rw [mul_assoc]
  exact (slope_compare s.left.charts (left_mem_Icc.mpr s.band.strict.le) hg (hd s h₁ C)).2.trans
    (mul_le_mul_of_nonneg_left he (by norm_num))

end Vacuum.Geometry.Spin.Spherical.Launch
