module

public import Vacuum.Geometry.TransportProduct
public import Vacuum.Flow.Lift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One differentiated geodesic flow. Quantitative control of the
state field and its tangent lift on fixed compact sets uses exactly
one derivative. The ray length will be a state component. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Transport

open Set Filter Metric
open scoped Topology ContDiff
universe u

variable {X E F G : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n m : ℕ} {x : X} {f g : X → E} {h : X → F}
  {A B C : ℝ}

open Vacuum.Flow

theorem compact_size (n : ℕ) {K : Set X} (hk : IsCompact K)
    (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, Size n f x A := by
  induction n generalizing E with
  | zero =>
    obtain ⟨A,ha⟩ := hk.exists_bound_of_continuousOn
      (show ContinuousOn f K from fun _ hx => (hs _ hx).continuousAt.continuousWithinAt)
    exact ⟨|A|,abs_nonneg _,fun x hx =>
      Size.zero (hs x hx) ((ha x hx).trans (le_abs_self _))⟩
  | succ n ih =>
    obtain ⟨A,ha⟩ := hk.exists_bound_of_continuousOn
      (show ContinuousOn f K from fun _ hx => (hs _ hx).continuousAt.continuousWithinAt)
    obtain ⟨B,hB,hb⟩ := ih (f:=fderiv ℝ f) (fun x hx =>
      (hs x hx).fderiv_right (by simp))
    exact ⟨max A B,hB.trans (le_max_right ..),fun x hx =>
      Size.succ (hs x hx) ((ha _ hx).trans (le_max_left ..)) ((hb _ hx).mono (le_max_right ..))⟩

def lift (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (f : E → E)
    (z : E × (X →L[ℝ] E)) : E × (X →L[ℝ] E) :=
  (f z.1,(fderiv ℝ f z.1).comp z.2)

theorem lift_regular {f : E → E} {z : E × (X →L[ℝ] E)}
    (h : ContDiffAt ℝ ∞ f z.1) : ContDiffAt ℝ ∞ (lift X f) z :=
  (h.comp z contDiffAt_fst).prodMk (((h.fderiv_right (by simp)).comp z
    contDiffAt_fst).clm_comp contDiffAt_snd)

theorem seed_near (h : Near (n+1) f g x A) : Near n (seed f) (seed g) x A := by
  exact ((h.lower (Nat.le_succ n)).pair h.derivative).mono (max_le le_rfl le_rfl)

theorem Size.prod_op {H : E →L[ℝ] F →L[ℝ] G}
    (hH : ∀ u v, ‖H u v‖ ≤ ‖u‖*‖v‖)
    (hf : Size n f x A) (hh : Size n h x B) :
    Size n (fun y => H (f y) (h y)) x (2^n*A*B) := by
  have hm : ‖H‖ ≤ 1 := H.opNorm_le_bound zero_le_one fun u =>
    by rw [one_mul]; exact (H u).opNorm_le_bound (norm_nonneg _) (hH u)
  exact ((hf.post H).mono (mul_le_of_le_one_left hf.nonneg hm)).apply hh

theorem Size.clm_comp {F' : X → E →L[ℝ] F} {G' : X → G →L[ℝ] E}
    (hf : Size n F' x A) (hg : Size n G' x B) :
    Size n (fun y => (F' y).comp (G' y)) x (2^n*A*B) :=
  prod_op (H:=ContinuousLinearMap.compL ℝ G E F) (fun u v => u.opNorm_comp_le v) hf hg

set_option maxHeartbeats 500000 in
theorem lift_price [FiniteDimensional ℝ E] (n : ℕ)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set E} (hs : IsCompact S) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : E → E} {z : E × (X →L[ℝ] E)} {A},
      z ∈ S ×ˢ closedBall 0 R → Near (n+1) f g z.1 A →
      Near n (lift X f) (lift X g) z (C*A) := by
  let P := X →L[ℝ] E
  let T := S ×ˢ closedBall (0:P) R
  have ht : IsCompact T := hs.prod (isCompact_closedBall _ _)
  obtain ⟨B,hB,hb⟩ := compact_size n ht
    (f:=Prod.fst) (fun _ _ => contDiffAt_fst)
  obtain ⟨D,hD,hd⟩ := compact_size n ht
    (f:=Prod.snd) (fun _ _ => contDiffAt_snd)
  let K := Size.scale n B
  have hK : 0 ≤ K := by unfold K Size.scale; positivity
  refine ⟨K + 2^n*K*D,by positivity,?_⟩
  intro f g z A hz hh
  have hA := hh.error.nonneg
  have hu := (hh.error.lower (Nat.le_succ n)).comp (hb z hz)
  have hr := hh.derivative.error.comp (hb z hz)
  have hv := hr.clm_comp (hd z hz)
  refine ⟨lift_regular hh.ref,((hu.pair hv).mono ?_).congr ?_⟩
  · change max (K*A) (2^n*((K*A))*D) ≤ _
    rw [add_mul]
    apply max_le (le_add_of_nonneg_right (by positivity))
    exact (show 2^n*((K*A))*D = 2^n*K*D*A by ring).trans_le
      (le_add_of_nonneg_left (by positivity))
  exact Eventually.of_forall fun _ => rfl

end Vacuum.Geometry.Transport
