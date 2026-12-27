module

public import Vacuum.Geometry.TubeLaunch
public import Vacuum.Cap.Jet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact conversion between the Cartesian word estimates supplied
by the harmonic launch and the derivative norms used in the optical
flow. The only dimensional loss is a finite constant. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Transport

open Set Filter Metric
open scoped Topology ContDiff

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : X} {A : ℝ}

theorem Size.null (h : 0 ≤ A) : Size n (0 : X → E) x A := by
  refine ⟨contDiffAt_const,?_⟩
  intro i hi
  cases i with
  | zero => simpa using h
  | succ i =>
    change ‖iteratedFDeriv ℝ (i+1) (fun _ : X => (0:E)) x‖ ≤ A
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
    exact h

theorem Size.sum {ι : Type} (s : Finset ι) {f : ι → X → E}
    (h : ∀ i, Size n (f i) x A) : Size n (∑ i ∈ s, f i) x (s.card*A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]; exact null le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (↑s.card*A)]
    exact (h a).add ih

theorem norm_coord (i : Fin 4) : ‖coord i‖ ≤ 1 :=
  (coord i).opNorm_le_bound zero_le_one (fun z => by rw [one_mul]; exact norm_le_pi_norm z i)

theorem norm_axis (i : Fin 4) : ‖axis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  simp only [axis_apply]
  split <;> simp

theorem Size.assemble {F : X → Vec →L[ℝ] E}
    (h : ∀ i, Size n (fun y => F y (axis i)) x A) : Size n F x (4*A) := by
  let L (i : Fin 4) : E →L[ℝ] Vec →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ Vec E (coord i)
  have hl (i : Fin 4) : ‖L i‖ ≤ 1 := by
    apply (L i).opNorm_le_bound zero_le_one
    intro y
    change ‖(coord i).smulRight y‖ ≤ 1*‖y‖
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (norm_coord _) (norm_nonneg _)
  have hu (i : Fin 4) := ((h i).post (L i)).mono (mul_le_of_le_one_left (h i).nonneg (hl i))
  have hv := Size.sum Finset.univ hu
  rw [Finset.card_univ,Fintype.card_fin] at hv
  norm_num at hv
  apply hv.congr
  apply Eventually.of_forall
  intro y
  ext z
  rw [Finset.sum_apply]
  change (ContinuousLinearMap.apply ℝ E z) (∑ i, L i (F y (axis i))) = F y z
  rw [map_sum]
  change ∑ i, z i • F y (axis i) = F y z
  simp_rw [← map_smul,← map_sum,vec_expand]

theorem Size.axis {F : X → Vec →L[ℝ] E} (h : Size n F x A) (i : Fin 4) :
    Size n (fun y => F y (Geometry.axis i)) x A := by
  let L : (Vec →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (Geometry.axis i)
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun z => by
    rw [one_mul]
    exact (z.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_axis i)))
  exact (h.post L).mono (mul_le_of_le_one_left h.nonneg hl)

variable {u : Vec} {v : Vec → ℝ}

theorem snoc (w : List (Fin 4)) (i : Fin 4) :
    Cap.jet (w ++ [i]) v = Cap.jet w (D (axis i) v) := by
  induction w with
  | nil => rfl
  | cons j w ih => exact congrArg (D (axis j)) ih

theorem from_axes (hs : ContDiffAt ℝ ∞ v u)
    (h : ∀ w : List (Fin 4), w.length ≤ n → |Cap.jet w v u| ≤ A) :
    Size n v u (4^n*A) := by
  induction n generalizing v with
  | zero => rw [pow_zero,one_mul]; exact Size.zero hs (h [] le_rfl)
  | succ n ih =>
    have hv : ‖v u‖ ≤ A := h [] (Nat.zero_le _)
    have ha := (norm_nonneg _).trans hv
    refine Size.succ hs (hv.trans (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num)))) ?_
    rw [pow_succ',mul_assoc]
    apply Size.assemble
    intro i
    apply ih ((hs.fderiv_right (by simp : ∞+1 ≤ ∞)).clm_apply contDiffAt_const)
    intro w hw
    change |Cap.jet w (D (axis i) v) u| ≤ A
    rw [← snoc]
    exact h _ (by simp; omega)

theorem to_axes (h : Size n v u A) (w : List (Fin 4)) (hw : w.length ≤ n) :
    |Cap.jet w v u| ≤ A := by
  induction w using List.reverseRecOn generalizing n v with
  | nil => exact h.value
  | append_singleton w i ih =>
    rw [snoc]
    simp at hw
    cases n with
    | zero => omega
    | succ n => exact ih (h.derivative.axis i) (by omega)

end Vacuum.Geometry.Transport
