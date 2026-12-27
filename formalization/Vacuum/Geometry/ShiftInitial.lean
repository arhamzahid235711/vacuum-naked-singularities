module

public import Vacuum.Geometry.CombinedPrice
public import Vacuum.Geometry.FrontDyadic
public import Vacuum.Geometry.OriginLift
import Mathlib.Tactic.Positivity

/-! Displacement at the actual smooth initial cap. The front is the
shifted surface u=0. Its initial H^n charge uses the raw chart size,
without any improved flux assumption. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

theorem first_shift (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M E f z c η}, First n M E f z c η → η ≤ 1 →
      ∀ v ∈ doubled, slice 0 v (cutSq n (liftReal f)) ≤ K*η^2 := by
  have hm : n ≤ n+2 := by omega
  have hp := (Sample.lift n).of_le hm
  obtain ⟨K,hK,hk⟩ := hp.price Sample.mem
  refine ⟨volume.real disk * K,mul_nonneg measureReal_nonneg hK,?_⟩
  intro M E f z c η h he v hv
  have hc : IsCompact disk := isCompact_Icc
  let F := cutSq n (liftReal f)
  have hr : ContinuousOn (F ∘ place 0 v) disk := by
    intro y hy
    let p := h.sample he (h.band.front hv hy)
    exact ((cutSq_cont (hp.first p)).comp (f:=place 0 v)
      (place_regular _ _ _ 1).continuousAt).continuousWithinAt
  have hh : IntegrableOn (fun _ : Point => K*η^2) disk :=
    integrableOn_const hc.measure_lt_top.ne
  apply (integral_mono_ae (hr.integrableOn_compact hc) hh ?_).trans
  · rw [setIntegral_const,smul_eq_mul,mul_assoc]
  filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
  exact (cutSq_le n (liftReal f) (place 0 v y)).trans (hk (h.sample he (h.band.front hv hy)))

namespace Evolved

variable {n N : ℕ} {c B η : ℝ} {H J : ℕ → Side}

def Positioned (N : ℕ) (H : ℕ → Side) := ∀ i < N, ShiftSeam (H i).f (H (i+1)).f

theorem shifted (hn : 8 ≤ n) (C : Cutoff) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {N c B η H J}, Evolved n N c B η H J →
      Positioned N H → B ≤ δ → η ≤ δ → ∀ i ≤ N,
      ShiftBound n (H i).f (K*cost n N c η B H J) := by
  obtain ⟨δ,K,hδ,hK,hk⟩ := satisfied hn C
  obtain ⟨L,hL,hl⟩ := first_shift n
  have hr := incrementCost_nonneg n
  refine ⟨δ,2*L+2*incrementCost n*K,hδ,by positivity,?_⟩
  intro N c B η H J g hj hb he
  have hp := (hk g hb he charge).2
  have hs := g.step 0 (Nat.zero_le _)
  have ht := hl g.core hs.small 1 (left_mem_Icc.mpr (by norm_num))
  have hc := g.base_cost charge
  have hu : η^2 ≤ cost n N c η B H J := (le_add_of_nonneg_right (by positivity)).trans hc
  have hv := (sq_nonneg _).trans hu
  have hh := dyadic_shift (M:=fun i => (H i).M) (E:=fun i => (H i).E)
    (f:=fun i => (H i).f) (z:=fun i => (H i).z) (n:=n) (mul_nonneg hK hv)
    (mul_nonneg hL (sq_nonneg _)) hs.band.zero
    (fun i hi => (g.step i hi).left.moving.toStepBudget)
    (fun i hi => (hp i hi).clock) ht hj
  intro i hi
  apply (hh i hi).mono
  rw [add_mul,mul_assoc 2 L,mul_assoc _ K]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hL) (by norm_num))
    le_rfl

end Evolved

end Vacuum.Geometry.Spin.Spherical.Launch
