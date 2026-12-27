module

public import Vacuum.Geometry.SlopeWords
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Recover the tilt at any order k≤n from one more angular
shift derivative, or recover this derivative from the tilt.
The shared nonlinear error costs the product of the *old*
small and large tilt measurements. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.TiltSample

open Calc Filter Set Complex
open scoped Topology

variable {n k : ℕ} {K : Set Vec}

def loss (s : TiltSample n K) := size (low n) s * size n s

def common (s : TiltSample n K) :=
  sumSq n (tiltC s.f s.z) s.x + s.loss

theorem loss_nonneg (s : TiltSample n K) : 0 ≤ s.loss :=
  mul_nonneg (tiltSize_nonneg ..) (tiltSize_nonneg ..)

theorem common_nonneg (s : TiltSample n K) : 0 ≤ s.common :=
  add_nonneg (sumSq_nonneg ..) s.loss_nonneg

theorem remainder (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Rated x n (fun s : TiltSample n K => tiltRemainder s.f) loss := by
  have ht := (gap n hc hk).product (gradient_fit n K)
  apply (ht.top.smooth rawA_coeff hc hk mem).factor_le
    (by norm_num : (0:ℝ) ≤ 2) loss_nonneg
  intro s
  rw [loss,two_mul,mul_comm (size n _)]

theorem discrepancy (ho : k ≤ n) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Rated x k (fun s : TiltSample n K => tiltC s.f s.z - tiltRemainder s.f) common := by
  have ht := ((Rated.self (c_fit n hc hk).top.regular).mono
    (b:=common) (fun s => le_add_of_nonneg_right s.loss_nonneg)).sub
      ((remainder n hc hk).mono fun _ => le_add_of_nonneg_left (sumSq_nonneg ..))
  obtain ⟨C,hC,he⟩ := ht.bound
  exact ⟨fun s => (ht.regular s).of_le (Nat.cast_le.mpr ho),common_nonneg,C,hC,
    fun s => (sumSq_mono ho _ _).trans (he s)⟩

theorem direct (ho : k ≤ n) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Rated x k (fun s : TiltSample n K => slope s.z)
      (fun s => s.common + angularSum k (liftReal s.f) s.x) := by
  have hg (s : TiltSample n K) : ContDiffAt ℝ k (slopeGrad s.f) s.x :=
    ((gradient_fit n K).top.regular s).of_le (Nat.cast_le.mpr ho)
  have ht := ((Rated.self hg).smooth polarSpeed_coeff hc hk mem).mono
    (b:=fun s => s.common + angularSum k (liftReal s.f) s.x)
    (fun s => by
      rw [gradient_energy (s.lifted.of_le (Nat.cast_le.mpr (Nat.succ_le_succ ho)))]
      exact le_add_of_nonneg_left s.common_nonneg)
  apply (((discrepancy ho hc hk).mono
    (fun _ => le_add_of_nonneg_right (angularSum_nonneg ..))).add ht).congr
  intro s
  filter_upwards [s.regular.eventually (Inputs.finite _)] with y hy
  exact (slope_direct (hy.differentiableAt (by simp)) s.z).symm

theorem inverse (ho : k ≤ n) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Rated x k (fun s : TiltSample n K => slopeGrad s.f)
      (fun s => s.common + sumSq k (slope s.z) s.x) := by
  have hz (s : TiltSample n K) : ContDiffAt ℝ k (slope s.z) s.x :=
    s.regular_z.of_le (Nat.cast_le.mpr ho)
  have ht := (Rated.self hz).mono
    (b:=fun s => s.common + sumSq k (slope s.z) s.x)
    (fun s => le_add_of_nonneg_left s.common_nonneg)
  apply ((ht.sub ((discrepancy ho hc hk).mono
    (fun _ => le_add_of_nonneg_right (sumSq_nonneg ..)))).smooth
      polarInverse_coeff hc hk mem).congr
  intro s
  filter_upwards [s.regular.eventually (Inputs.finite _),
    Calc.patch_open.eventually_mem (hk s.mem)] with y hy hx
  exact (slope_inverse (hy.differentiableAt (by simp)) s.z hx).symm

end Vacuum.Geometry.Spin.Spherical.Round.TiltSample
