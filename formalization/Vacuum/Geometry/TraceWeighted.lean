module

public import Vacuum.Geometry.TraceLong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pointwise signed-seam comparison of the ordinary transverse
derivative of the actual trace list and the measured high-order
quantities. Five spare conormal orders suffice.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Filter Set Shell MeasureTheory
open scoped Topology

theorem U1.normal_control (n : ℕ) (t : U1) :
    Control n (fun s : Site (n+1) => normal (t.deviation s.M s.E)) Site.normalRate := by
  cases t with
  | screen j => exact (coord_normal (n+1) j).less (Nat.le_succ n)
  | shift j => exact (shift_normal (n+1) j).less (Nat.le_succ n)
  | boost => simpa only [deviation,reference,value,sub_zero] using
      (boost_normal (n+1)).less (Nat.le_succ n)
  | long => simpa only [deviation,reference,value,sub_zero] using
      (longitudinal_normal (n+1)).less (Nat.le_succ n)
  | spin => exact (spin_normal (n+1)).less (Nat.le_succ n)
  | trace => exact (expansion_normal (n+1)).less (Nat.le_succ n)
  | outgoing => exact (outgoing_normal (n+1)).less (Nat.le_succ n)
  | shear => simpa only [deviation,reference,value,sub_zero] using
      (outgoing_shear_normal (n+1)).less (Nat.le_succ n)
  | transverse => simpa only [deviation,reference,value,sub_zero] using
      (transverse_normal (n+1)).less (Nat.le_succ n)
  | curvature i => simpa only [deviation,reference,value,sub_zero] using
      (low_second n i.succ_ne_zero).mono Site.row_normal

theorem U1.weighted (k : ℕ) (t : U1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec},
      ClassicalAt M E (k+1) x → x ∈ RatioBand.full → geometrySum (k+1) M E x ≤ 1 →
      weightedSum k (1/3) (t.deviation M E) x +
      weightedSum k (2/3) (normal (t.deviation M E)) x ≤ A *
      (2*geometrySum (k+1) M E x + weightedLow (k+1) (W M E) x) := by
  obtain ⟨C,hC,hc⟩ := ((t.control (k+1)).less (Nat.le_succ k)).estimate
    (RatioBand.compact (-1) (1/3)) RatioBand.included
  obtain ⟨D,hD,hd⟩ := (t.normal_control k).estimate
    (RatioBand.compact (-1) (1/3)) RatioBand.included
  refine ⟨C+D*2,by positivity,?_⟩
  intro M E x h hx hg
  let s : Site (k+1) := ⟨M,E,x,h,(geometrySum_mono (low_le _) _ _ _).trans hg⟩
  rw [add_mul,mul_assoc D]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (hc s hx) (mag_nonneg (1/3) s.x)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (s.weighted_trace hg) hC
  apply (mul_le_mul_of_nonneg_left (hd s hx) (mag_nonneg (2/3) s.x)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.weighted_normal hg) hD

end Vacuum.Geometry.Spin.Spherical.Calc
