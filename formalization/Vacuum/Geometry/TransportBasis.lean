module

public import Vacuum.Geometry.TransportSmooth
import Mathlib.Tactic.Positivity

/-! Passing from the lifted endpoint to the original derivative
norms. The norm of the Cartesian product is the maximum. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Transport

open Set Filter Metric Vacuum.Flow
open scoped Topology ContDiff NNReal
universe u

variable {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {f g : E → E} {p q : X → E} {x : X} {y z : ℝ → X → E}
  {K L : Set X} {S : Set E} {A B t : ℝ}

theorem Size.fst {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : X → E × F} (hh : Size n h x A) : Size n (fun v => (h v).1) x A := by
  let L := ContinuousLinearMap.fst ℝ E F
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by
    intro z; rw [one_mul]; exact norm_fst_le z)
  exact (hh.post L).mono (mul_le_of_le_one_left hh.nonneg hl)

theorem Size.snd {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : X → E × F} (hh : Size n h x A) : Size n (fun v => (h v).2) x A := by
  let L := ContinuousLinearMap.snd ℝ E F
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by
    intro z; rw [one_mul]; exact norm_snd_le z)
  exact (hh.post L).mono (mul_le_of_le_one_left hh.nonneg hl)

theorem Size.seed (hp : Size (n+1) p x A) : Size n (Flow.seed p) x A :=
  ((hp.lower (Nat.le_succ _)).pair hp.derivative).mono (max_le le_rfl le_rfl)

theorem Near.from_seed (h : Near n (Flow.seed p) (Flow.seed q) x A) : Near (n+1) p q x A := by
  have hs : ContDiffAt ℝ ∞ p x := h.smooth.fst
  have ht : ContDiffAt ℝ ∞ q x := h.ref.fst
  refine ⟨ht,Size.succ (hs.sub ht) h.error.fst.value ?_⟩
  have hh : Size n (fderiv ℝ p - fderiv ℝ q) x A := h.error.snd
  apply hh.congr
  filter_upwards [(hs.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
    (ht.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy hz
  exact (fderiv_sub (hy.differentiableAt one_ne_zero) (hz.differentiableAt one_ne_zero)).symm

theorem Size.near_zero (hp : Size n p x A) : Near n p 0 x A :=
  ⟨contDiffAt_const,by rw [sub_zero]; exact hp⟩

theorem Near.remove_zero (hp : Near n p 0 x A) : Size n p x A := by
  simpa only [sub_zero] using hp.error

theorem lift_zero (X E : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : lift X (0 : E → E) = 0 := by
  funext z
  change ((0:E),(fderiv ℝ (Function.const E (0:E)) z.1).comp z.2) = (0,0)
  rw [fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_comp]

theorem Size.lipschitz (hB : 0 ≤ B) (hs : Convex ℝ S)
    (h : ∀ z ∈ S, Size (n+1) f z B) : LipschitzOnWith ⟨B,hB⟩ f S :=
  hs.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun _ hz => (h _ hz).smooth.differentiableAt (by simp))
    (fun _ hz => (h _ hz).derivative.value)

end Vacuum.Geometry.Transport
