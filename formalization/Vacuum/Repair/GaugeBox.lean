module

public import Vacuum.Repair.ReducedRicci

/-!
# Bianchi makes the gauge satisfy a homogeneous wave with zeroth-order potential
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {T R : ℝ} {p : Space} {U : Column Entry} {x : Vec}

namespace Reduced
variable (h : Reduced T p R U)
include h

lemma gauge_regular (hx : x ∈ h.M.domain) (i : Four) :
    ContDiffAt ℝ ∞ (gauge U i) x := h.traced_smooth hx i

lemma ricci_agree (hx : x ∈ h.M.domain) (i j : Four) :
    ricc h.M i j =ᶠ[𝓝 x] fun y => (P i (gauge U j) y + P j (gauge U i) y)/2 :=
  (h.M.isOpen.eventually_mem hx).mono fun _ hy => h.reduced_ricci hy i j

lemma ricci_smooth (hx : x ∈ h.M.domain) (i j : Four) :
    ContDiffAt ℝ ∞ (ricc h.M i j) x :=
  (((P_smooth i (h.gauge_regular hx j)).add
    (P_smooth j (h.gauge_regular hx i))).div_const 2).congr_of_eventuallyEq
      (h.ricci_agree hx i j)

lemma P_ricci (hx : x ∈ h.M.domain) (a i j : Four) : P a (ricc h.M i j) x =
    (P a (P i (gauge U j)) x + P a (P j (gauge U i)) x)/2 := by
  have hs := P_smooth i (h.gauge_regular hx j)
  have ht := P_smooth j (h.gauge_regular hx i)
  rw [P_congr a (h.ricci_agree hx i j),P_half a (hs.add ht),P_add a hs ht]

lemma P_combination (hx : x ∈ h.M.domain) (a b c : Four) :
    P a (ricc h.M b c) x + P b (ricc h.M a c) x - P c (ricc h.M a b) x =
      P a (P b (gauge U c)) x := by
  rw [h.P_ricci hx,h.P_ricci hx,h.P_ricci hx,P_comm b a (h.gauge_regular hx c),
    P_comm c a (h.gauge_regular hx b),P_comm c b (h.gauge_regular hx a)]
  ring

lemma traced_Γ (hx : x ∈ h.M.domain) (d : Four) :
    (∑ a, ∑ b, invg h.M x a b * h.M.Γ x (unit4 a) (unit4 b) d) =
      ∑ l, invg h.M x d l * gauge U l x := by
  have he (a b) : h.M.Γ x (unit4 a) (unit4 b) d =
      ∑ l, invg h.M x d l * lc h.M l a b x :=
    (raise_index hx _ _).symm
  have hh (l) : gauge U l x = ∑ a, ∑ b, invg h.M x a b * lc h.M l a b x := by
    simp only [h.lc_value hx,h.inv_eq,gauge_value]
  simp only [he,hh,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

lemma gauge_connection (hx : x ∈ h.M.domain) (c : Four) :
    (∑ a, ∑ b, invg h.M x a b * (2 * h.M.ric x
      (h.M.Γ x (unit4 a) (unit4 b)) (unit4 c))) =
      ∑ d, ∑ l, (2 * invg h.M x d l * ricc h.M d c x) * gauge U l x := by
  calc
    _ = ∑ d, (2 * ricc h.M d c x) *
        (∑ a, ∑ b, invg h.M x a b * h.M.Γ x (unit4 a) (unit4 b) d) := by
      simp only [fun a b => ricci_expand h.M x (h.M.Γ x (unit4 a) (unit4 b)) (unit4 c),
        Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by unfold ricc; ring
    _ = _ := by
      simp only [h.traced_Γ hx,Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => by ring

theorem gauge_box (hx : x ∈ h.M.domain) (c : Four) :
    box4 (current U x) (gauge U c) x =
      ∑ d, ∑ l, (2 * invg h.M x d l * ricc h.M d c x) * gauge U l x := by
  have ht := derivative_bianchi hx (contDiffAt_infty.mp (h.smooth hx) 3) c
  simp only [h.P_combination hx,mul_sub,Finset.sum_sub_distrib,h.gauge_connection hx] at ht
  exact sub_eq_zero.mp ht

end Reduced

end Einstein
end Vacuum.Repair
