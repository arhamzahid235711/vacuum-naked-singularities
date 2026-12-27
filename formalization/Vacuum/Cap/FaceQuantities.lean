module

public import Vacuum.Cap.ShapeJets

/-! Pointwise quantities used for recovery on a cut. The improved terms
are the already transported boost and the two incoming screen velocities.
The derivative in the L direction is absent from the angular costs. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

variable (P : Face)

def curvature (x : Vec) := bulk P.M P.N P.E P.F x
def entry (j : Entry) : Scalar := connectionField P.M P.E j - connectionField P.N P.F j
def drift (i j : Slot) (x : Vec) := velocity P.E i j x - velocity P.F i j x
def boost : Scalar := boostPair P.M P.E - boostPair P.N P.F
def screen : Scalar := screenSpin P.M P.E - screenSpin P.N P.F
def difference (x : Vec) :=
  connectionGap P.M P.N P.E P.F x + frameGapSum P.E P.F x
def weighted (x : Vec) := loss x ^ 2 * P.difference x
def first (x : Vec) := square P.boost x + P.drift 2 0 x ^ 2 + P.drift 3 0 x ^ 2
def gradients (x : Vec) :=
  angular P.incoming x + angular P.traceN x + angular P.outgoing x + angular P.traceL x
def envelopeCost (x : Vec) (ε : ℝ) :=
  P.curvature x + ε^2 * (P.weighted x + P.gradients x)
def rawControl (x : Vec) (ε : ℝ) := P.envelopeCost x ε + P.first x

structure Sample (n : ℕ) (x : Vec) (ε : ℝ) : Prop where
  left : SmallFields P.M P.E n x ε
  right : SmallFields P.N P.F n x ε

theorem curvature_nonneg (x : Vec) : 0 ≤ P.curvature x := density_nonnegative ..
theorem difference_nonneg (x : Vec) : 0 ≤ P.difference x :=
  add_nonneg (connectionGap_nonneg ..) (frameGapSum_nonneg ..)
theorem weighted_nonneg (x : Vec) : 0 ≤ P.weighted x :=
  mul_nonneg (sq_nonneg _) (P.difference_nonneg x)
theorem first_nonneg (x : Vec) : 0 ≤ P.first x :=
  add_nonneg (add_nonneg (normSq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
theorem gradients_nonneg (x : Vec) : 0 ≤ P.gradients x :=
  add_nonneg (add_nonneg (add_nonneg (angular_nonneg ..) (angular_nonneg ..))
    (angular_nonneg ..)) (angular_nonneg ..)
theorem envelope_nonneg (x : Vec) (ε : ℝ) : 0 ≤ P.envelopeCost x ε :=
  add_nonneg (P.curvature_nonneg x)
    (mul_nonneg (sq_nonneg _) (add_nonneg (P.weighted_nonneg x) (P.gradients_nonneg x)))
theorem raw_nonneg (x : Vec) (ε : ℝ) : 0 ≤ P.rawControl x ε :=
  add_nonneg (P.envelope_nonneg x ε) (P.first_nonneg x)

variable {P} {x : Vec} {n : ℕ} {ε : ℝ} {i a : Slot}

theorem drift_le (P : Face) (x : Vec) (i j : Slot) : P.drift i j x ^ 2 ≤ P.difference x := by
  have hd := sq_le_sq.mpr (show |P.drift i j x| ≤ |Real.sqrt (frameGapSum P.E P.F x)| by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact velocity_gap ..)
  rw [Real.sq_sqrt (frameGapSum_nonneg ..)] at hd
  exact hd.trans (le_add_of_nonneg_left (connectionGap_nonneg ..))

namespace Sample

variable (h : P.Sample n x ε)

include h

theorem region : Annular x := h.left.chart.annulus
theorem tiny : ε^2 ≤ 1 := by nlinarith only [h.left.size,h.left.small.nonneg]

theorem clock : bound x ε ≤ loss x :=
  mul_le_of_le_one_left (loss_pos _) h.tiny

theorem gain : P.difference x ≤ P.difference x * loss x :=
  le_mul_of_one_le_right (P.difference_nonneg x) (loss_large h.region)

theorem conn (j : Entry) :
    normSq (P.entry j x) ≤ P.difference x * loss x := by
  rw [entry,Pi.sub_apply,gap_entry]
  exact (gap_entry_bound P.M P.N P.E P.F h.region j).trans
    (mul_le_mul (le_add_of_nonneg_right (frameGapSum_nonneg P.E P.F x))
      (loose_entry h.region j) (mag_nonneg ..) (P.difference_nonneg _))

theorem scalar (ha : Normal a) :
    normSq ((P.system a).scalar x) ≤ P.difference x*loss x := by
  rcases ha with rfl|rfl
  · change normSq (shapeScalar P.M P.E 0 x - shapeScalar P.N P.F 0 x) ≤ _
    rw [trace_entry h.left.chart.optical,trace_entry h.right.chart.optical,
      sub_sub_sub_cancel_right]
    exact h.conn .Bbar
  · change normSq (shapeScalar P.M P.E 1 x - shapeScalar P.N P.F 1 x) ≤ _
    rw [scalarL_eq,scalarL_eq,← map_sub,normSq_conj]
    exact (dCm (measured_gap P.M P.N P.E P.F h.region)).trans
      ((le_add_of_nonneg_right (frameGapSum_nonneg ..)).trans h.gain)

theorem shear (ha : Normal a) :
    normSq ((P.system a).shear x) ≤ P.difference x*loss x := by
  rcases ha with rfl|rfl
  · exact h.conn .Bm
  · change normSq (shapeShear P.M P.E 1 x - shapeShear P.N P.F 1 x) ≤ _
    rw [shearL_eq,shearL_eq,← map_sub,normSq_conj]
    exact h.conn .Cbar

end Sample

def wave (P : Face) (i : Fin 5) (x : Vec) := W P.M P.E x i - W P.N P.F x i

theorem wave_one (P : Face) (x : Vec) : normSq (P.wave 1 x) ≤ P.curvature x :=
  density1 (x 0/x 1) (W P.M P.E x-W P.N P.F x)

theorem wave_late (P : Face) (hx : Annular x) {j : Fin 5} (hj : 2 ≤ j) :
    normSq (P.wave j x) ≤ P.curvature x :=
  (le_mul_of_one_le_left (normSq_nonneg _) hx.band.strong).trans
    (density_high (x 0/x 1) (W P.M P.E x-W P.N P.F x) hj)

theorem wave_extreme (P : Face) (hx : Annular x) :
    x 0 ^ 2 * normSq (P.wave 0 x) ≤ 4 * P.curvature x := by
  have ho : x 0 ^ 2 ≤ 4*power (x 0/x 1) := by
    have hg := mul_le_mul hx.v_bound hx.band.sq_lower (sq_nonneg _) (by norm_num)
    rw [← mul_pow,mul_div_cancel₀ _ hx.inside.2.ne'] at hg
    exact hg
  exact (mul_le_mul_of_nonneg_right ho (normSq_nonneg _)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (density0 (x 0/x 1) (W P.M P.E x-W P.N P.F x)) (by norm_num))

theorem codazzi (P : Face) (hx : Annular x) (ha : Normal a) :
    normSq (codazziW P.M P.E a x - codazziW P.N P.F a x) ≤ P.curvature x := by
  rcases ha with rfl|rfl
  · exact P.wave_one x
  · simp only [codazziW,one_ne_zero,ite_false,← map_sub,normSq_conj]
    exact P.wave_late hx (j:=3) (by decide)

end Vacuum.Cap.Comparison.Face
