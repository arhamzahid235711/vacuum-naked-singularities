module

public import Vacuum.Geometry.ShiftReserve
import Mathlib.Tactic.Positivity

/-! Lift angular and time estimates of the moving front back to the
full signed tile. The high tilt comparison used after outgoing shape
recovery needs only the as-yet-unrecovered tilt through order n. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Filter Set Complex
open scoped Topology

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes} {F : Scalar}
    {n k : ℕ} {a b e B A R : ℝ}

theorem lift_stationary (hs : SignedBand a b)
    (h : RayDomain k (RatioBand.strip a b) F)
    (hv : ∀ x ∈ RatioBand.strip a b, normal F =ᶠ[𝓝 x] fun _ => 0)
    (ha : cutMass 0 (sumSq k F) ≤ A) :
    Attains (RatioBand.strip a b) (sumSq k F) A := by
  apply (cut_lift hs.zero h.sum_cont (fun _ => sumSq_nonneg ..) ha).lower
  filter_upwards [ae_restrict_mem h.compact.measurableSet,ae_restrict_of_ae (Wedge.away 0 0)]
    with x hx h₀
  obtain ⟨r,R,hR,t,ht,rfl,hm⟩ := hs.reaches _ hx h₀
  have he : atRatio 0 (separate (r.point t)).2 = r.point 0 := by
    rw [SignedRay.label,atRatio_front]
    simp [SignedRay.point,place]
  rw [onRay,he]
  exact (SignedRay.steady (n:=k) (fun _ hy => h.smooth _ (hm hy))
    (fun _ hy => hv _ (hm hy)) (Ioc_subset_Icc_self ht)
    (left_mem_Icc.mpr (ht.1.le.trans ht.2))).le

namespace StepBudget

variable (h : StepBudget n M E f z (RatioBand.strip a b) e B) (hs : SignedBand a b)
include h hs

theorem shift_mixed (ho : k ≤ n+1) (ha : cutMass 0 (sumSq k (liftReal f)) ≤ A) :
    Attains (RatioBand.strip a b) (sumSq k (liftReal f)) A :=
  lift_stationary hs ⟨h.compact,(h.domain .Bm).patch_mem,(h.domain .Bm).annulus,
    fun _ hx => ((h.tilt_reserve _ hx).weaken ho).lifted⟩
    (fun _ hx => (h.tilted _ hx).lifted_fixed) ha

theorem slope_mixed (ho : k ≤ n) (ha : cutMass 0 (sumSq k (slope z)) ≤ A) :
    Attains (RatioBand.strip a b) (sumSq k (slope z)) A :=
  lift_stationary hs ⟨h.compact,(h.domain .Bm).patch_mem,(h.domain .Bm).annulus,
    fun _ hx => ((h.tilt_reserve _ hx).weaken (Nat.succ_le_succ ho)).slope_reg⟩
    (fun _ hx => (h.tilted _ hx).steady.mono fun _ hy => hy.N_slope) ha

theorem shift_angular_mixed (ha : cutMass 0 (angularSum n (liftReal f)) ≤ A) :
    Attains (RatioBand.strip a b) (angularSum n (liftReal f)) (A+A) := by
  have hd (i : Slot) (hi : Horizontal i) :
      Attains (RatioBand.strip a b) (sumSq n (du i (liftReal f))) A := by
    have hr : RayDomain n (RatioBand.strip a b) (du i (liftReal f)) :=
      h.ray fun _ hx => du_reg (h.tilt_reserve _ hx).lifted i
    apply lift_stationary hs hr (fun _ hx => (h.tilt_reserve _ hx).angular_fixed i)
    have ht := ((h.front_shift hs.zero).direction i).finite
    exact (ht.compare (h.angle_cont hs le_rfl) fun _ _ _ _ => angularSum_ge hi ..).trans ha
  exact (hd 2 (.inl rfl)).add (hd 3 (.inr rfl))

end StepBudget

theorem origin_reserve (n : ℕ) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ {a b M E f z e B A R P}, SignedBand a b →
      StepBudget n M E f z (RatioBand.strip a b) e B →
      ClockGain n M E f z (RatioBand.strip a b) A → ShiftBound n f R →
      cutMass 0 (sumSq n (slope z)) ≤ P → B^2 ≤ η →
      Attains (RatioBand.strip a b) (sumSq (n+1) (liftReal f))
        ((bundle (n+1)).card * (R+A+C*(A+5*B^4+P))) ∧
      Attains (RatioBand.strip a b) (tiltSize n f z)
        (R + (C*(A+5*B^4+P) + C*(A+5*B^4+P)) + P) := by
  obtain ⟨η,_,C,hη,_,hC,he⟩ := slope_recovery (le_refl n)
  refine ⟨η,C,hη,hC,?_⟩
  intro a b M E f z e B A R P hs h hc hf hp hb
  have ht := (he hs h hc hb).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) hC)
  refine ⟨h.shift_mixed hs le_rfl ((h.shift_reserve hs hc hf).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (Nat.cast_nonneg _))),?_⟩
  exact ((h.shift_mixed hs (Nat.le_succ n) hf.full).add (h.shift_angular_mixed hs ht)).add
    (h.slope_mixed hs le_rfl hp)

end Vacuum.Geometry.Spin.Spherical.Round
