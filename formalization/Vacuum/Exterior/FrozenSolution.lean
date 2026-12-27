module

public import Vacuum.Exterior.Stationary

/-!
# The terminal-value problem and its initial affine data

The trace estimate is for fixed nonzero damping. The separate
weak-power estimate for the outgoing integral uses only that the
damping has the favorable sign and the source is small.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Front
open Vacuum.Exterior.Angular Forward

def elapsed (a v : ℝ) := Real.log a - Real.log v

theorem nonnegative_time {a : ℝ} : MapsTo (elapsed a) (Ioc 0 a) (Ici 0) :=
  fun _ ht => sub_nonneg.mpr (Real.log_le_log ht.1 ht.2)

theorem weak_power {a v : ℝ} (hp₀ : 0 ≤ a) (ha : a ≤ 1) (hv : 0 < v) :
    elapsed a v ≤ 1000 * v ^ (-(1:ℝ)/1000) := by
  have hp := Real.add_one_le_exp (Real.log v * (-1/1000))
  rw [Real.rpow_def_of_pos hv]
  unfold elapsed
  linarith [Real.log_nonpos hp₀ ha]

variable {A : Front} {κ : ℝ} (S : A.Push κ)
def terminal (a v : ℝ) := shearTime S (elapsed a v)

theorem boundary_rate (R : A.Regular κ) (hc : A.compatible κ) {d K : ℝ}
    (hd : ∀ z, A.σ κ z ≤ -d) (hk : ∀ z, ‖(A.g z)⁻¹ * A.h z‖ ≤ K)
    {a v : ℝ} (hv : v ∈ Ioc 0 a) (x : Label) :
    ‖terminal S a v x - A.h x‖ ≤
      ‖A.g x‖ * (price (A.g x) * (a^(-d) * v^d) * K) := by
  have hp : 0 < a := hv.1.trans_le hv.2
  rw [terminal,shearTime,sub_right_comm,sub_self,zero_sub,norm_neg]
  have hk' := transport_bound S R (h_symmetric hc) (h_trace hc) hd (nonnegative_time hv) x
  have hw : Real.exp (-d * elapsed a v) = a^(-d) * v^d := by
    rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hv.1,← Real.exp_add,elapsed]
    congr 1
    ring
  have ht := hk'.trans (mul_le_mul_of_nonneg_left (hk _) (mul_nonneg (price_nonneg _)
    (Real.exp_pos _).le))
  rw [hw] at ht
  have hi := (norm_mul_le (A.g x) _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  rwa [← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (R.positive x).det_pos.ne'),one_mul] at hi


theorem boundary_value (R : A.Regular κ) (hc : A.compatible κ) {d K : ℝ}
    (hd : ∀ z, A.σ κ z ≤ -d) (hp : 0 < d)
    (hk : ∀ z, ‖(A.g z)⁻¹ * A.h z‖ ≤ K) {a : ℝ} (ha : 0 < a) (x : Label) :
    Tendsto (fun v => terminal S a v x) (𝓝[>] 0) (𝓝 (A.h x)) := by
  have hv : Tendsto (fun t : ℝ => t^d) (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuous_rpow_const hp.le).continuousWithinAt
      (x := 0) (s := Ioi 0)
    simpa [ContinuousWithinAt,Real.zero_rpow hp.ne'] using ht
  have hw := (((hv.const_mul (a^(-d))).const_mul (price (A.g x))).mul_const K).const_mul
    ‖A.g x‖
  simp only [mul_zero,zero_mul] at hw
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hw
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ha)]
    with t ht hu
  exact boundary_rate S R hc hd hk ⟨ht,hu⟩ x

theorem solve_frozen (R : A.Regular κ) (hc : A.compatible κ)
    (hh : ContDiff ℝ (1:ℕ) A.h) (hb : ContDiff ℝ (2:ℕ) A.b)
    (hl : ContDiff ℝ (2:ℕ) (A.spin κ)) {d K : ℝ}
    (hd : ∀ z, A.σ κ z ≤ -d) (hp : 0 < d)
    (hk : ∀ z, ‖(A.g z)⁻¹ * A.h z‖ ≤ K) {a : ℝ} (ha : 0 < a) :
    A.frozen a κ (terminal S a) := by
  refine ⟨by rw [terminal,elapsed,sub_self,terminal_time],?_⟩
  intro x
  refine ⟨boundary_value S R hc hd hp hk ha x,?_⟩
  intro v hv
  have hs := nonnegative_time hv
  refine ⟨time_sym S R hc hs x,time_trace S R hc hs x,?_⟩
  have ht : HasDerivAt (elapsed a) (-v⁻¹) v :=
    (Real.hasDerivAt_log hv.1.ne').const_sub _
  have he := (time_equation S R hc hh hb hl hs x).scomp v ht.hasDerivWithinAt
    nonnegative_time
  rw [neg_smul,← smul_neg, neg_sub] at he
  exact he


theorem terminal_power (R : A.Regular κ) (hc : A.compatible κ)
    (hh : Differentiable ℝ A.h) (hd : ∀ z, A.σ κ z ≤ 0)
    {B : ℝ} (hB : ∀ z, ‖(A.g z)⁻¹ * A.shearSource z‖ ≤ B) {a v : ℝ}
    (ha : a ≤ 1) (hv : v ∈ Ioc 0 a) (x : Label) :
    ‖terminal S a v x * (A.g x)⁻¹‖ ≤ (1000 * price (A.g x) * B) * v ^ (-(1:ℝ)/1000) := by
  have hn := (norm_nonneg _).trans (hB x)
  refine (increment_bound S R hc hh hd hB (nonnegative_time hv) x).trans ?_
  exact (mul_le_mul_of_nonneg_left (weak_power (hv.1.le.trans hv.2) ha hv.1)
    (mul_nonneg (price_nonneg (A.g x)) hn)).trans_eq (by ring)

theorem angular_regular {n : ℕ} (hh : ContDiff ℝ n A.h)
    (hb : ContDiff ℝ (n+1:ℕ) A.b)
    (hl : ContDiff ℝ (n+1:ℕ) (A.spin κ)) {a v : ℝ} (hv : v ∈ Ioc 0 a) :
    ContDiff ℝ n (terminal S a v) :=
  hh.sub (S.smooth hb (A.regular_operator hl) hh (nonnegative_time hv))

theorem interior_regular {n : ℕ} (hh : ContDiff ℝ n A.h)
    (hb : ContDiff ℝ (n+1:ℕ) A.b)
    (hl : ContDiff ℝ (n+1:ℕ) (A.spin κ)) {a : ℝ} {p : ℝ × Label} (hv : p.1 ∈ Ioo 0 a) :
    ContDiffAt ℝ n (Function.uncurry (terminal S a)) p := by
  let z := fun q : ℝ × Label => (elapsed a q.1,q.2)
  have hs : 0 < (z p).1 := sub_pos.mpr (Real.log_lt_log hv.1 hv.2)
  have hz : ContDiffAt ℝ n z p :=
    (contDiffAt_const.sub (contDiffAt_fst.log hv.1.ne')).prodMk contDiffAt_snd
  exact (hh.contDiffAt.comp p contDiffAt_snd).sub
    ((S.smooth_joint hb (A.regular_operator hl) hh (z := z p) hs).comp p hz)

end Front
end Vacuum.Exterior
