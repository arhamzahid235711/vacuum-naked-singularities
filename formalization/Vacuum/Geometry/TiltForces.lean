module

public import Vacuum.Geometry.TiltRateForce
import Mathlib.Tactic.Ring

/-!
Each transport identity is applied as an identity of germs. In
particular the resulting inequality is on the actual weighted
conormal sum of the derivative, with the integrating factor inside.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.SourcePoint

open Calc Set Filter Complex
open scoped Topology ComplexConjugate

variable {n : ℕ} {K : Set Vec} {i : Slot}

theorem trace_rate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Charge (fun s : SourcePoint n K =>
      normal (fun y => radialTwo y * deltaTrace s.M s.E s.f y)) := by
  have hh := TiltSample.gap n hc hk
  have hm := model_rate (hh.nonlinear hh).top
  have hp := physical_rate hc hk (step_trace n)
  apply ((hm.sub hp).smooth two_multiplier.forward hc hk (fun s => s.mem)).congr
  exact fun s => (trace_germ s.classical s.steady).symm

theorem boost_rate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Charge (fun s : SourcePoint n K =>
      normal (fun y => radialOne y * deltaBoost s.M s.E s.f s.z y)) := by
  have hm := model_rate ((TiltSample.gap n hc hk).nonlinear (TiltSample.boost n hc hk)).top
  have hp := physical_rate hc hk (step_boost n)
  apply ((hp.add hm).smooth one_multiplier.forward hc hk (fun s => s.mem)).congr
  exact fun s => (boost_germ s.classical s.steady).symm

theorem drift_rate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Later (fun s : SourcePoint n K =>
      normal (fun y => radialOne y * deltaCoord s.E s.f s.z 0 y)) := by
  have hm := model_rate ((TiltSample.gap n hc hk).nonlinear (TiltSample.c_fit n hc hk)).top
  have hp := physical_rate hc hk (step_drift n)
  have hu : Later (fun (s : SourcePoint n K) x =>
      tiltGap s.f x * tiltC s.f s.z x - driftPhysical s.M s.E x) :=
    (hm.sub hp).mono fun s => mul_le_mul_of_nonneg_left s.charge_later (mag_nonneg ..)
  have hd : Later (fun s : SourcePoint n K => deltaBoost s.M s.E s.f s.z) :=
    (Rated.self (fun s => s.boost_regular hc hk)).mono fun s =>
      (le_add_of_nonneg_left s.charge_nonneg).trans
        (le_mul_of_one_le_left (s.charge_nonneg.trans s.charge_later) s.singular_ge)
  apply ((hu.sub hd).smooth one_multiplier.forward hc hk (fun s => s.mem)).congr
  exact fun s => (drift_germ s.classical s.steady).symm

theorem angular_inner (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (hi : Horizontal i) :
    Charge (fun s : SourcePoint n K => du i (traceForce s.M s.E s.f)) := by
  have hm := model_rate (TiltSample.gap_square n hc hk hi)
  have hp := physical_rate hc hk (step_trace_angle n hi)
  apply (hm.sub hp).congr
  intro s
  filter_upwards [s.steady,s.classical.optical.optical_near,
    Calc.patch_open.eventually_mem (hk s.mem)] with y hy ho hx
  have hg : DifferentiableAt ℝ (tiltGap s.f) y :=
    (gap_regular (n:=1) (hy.regular.of_le (by simp)) hx hy.positive).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (connectionField s.M s.E .Bbar) y :=
    (trace_diff ho (polar_steady hx.1)).congr_of_eventuallyEq (polar_delta ho).symm
  have hd : DifferentiableAt ℝ (tracePhysical s.M s.E) y :=
    (hb.fun_mul hb).fun_add (ho.Bm_diff.fun_mul (cnj_diff ho.Bm_diff))
  exact (D_sub _ (hg.fun_mul hg) hd).symm

theorem angular_rate (hn : 1 ≤ n) (hc : IsCompact K) (hk : K ⊆ Calc.patch)
    (hi : Horizontal i) :
    Charge (fun s : SourcePoint n K =>
      normal (fun y => radialTwo y * du i (deltaTrace s.M s.E s.f) y)) := by
  apply ((angular_inner n hc hk hi).smooth two_multiplier.forward hc hk (fun s => s.mem)).congr
  intro s
  have h : TiltFrame n s.f s.z s.x := ⟨s.regular,s.regular_z,s.steady⟩
  have hd := h.delta_scalar s.classical.optical s.classical.reserve
  exact (trace_angular_germ s.classical s.steady
    (hd.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega))) hi).symm

theorem weighted {F : SourcePoint n K → Scalar} {Q : SourcePoint n K → ℝ}
    (h : Rated loc n F (fun s => mag (-(5/6)) s.x * Q s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, weightedSum n (5/6) (F s) s.x ≤ C * Q s := by
  obtain ⟨C,hC,he⟩ := h.bound
  refine ⟨C,hC,fun s => ?_⟩
  apply (mul_le_mul_of_nonneg_left (he s) (mag_nonneg (5/6) s.x)).trans
  rw [mul_left_comm,← mul_assoc (mag _ s.x),← mag_add s.classical.annulus,
    add_neg_cancel,mag_zero,one_mul]

end Vacuum.Geometry.Spin.Spherical.Round.SourcePoint
