module

public import Vacuum.Geometry.CollarLedger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp loss accounting for compositions and mixed products in the
spatial collar. In particular a factor differentiated once before
commutation is bounded to order k−1 with its original low threshold. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.Tame

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {P : Type*} {n k l i j : ℕ} {s : Ledger P n} {b c : Bool}
  {F G : P → Scalar}

theorem up (hr : ∀ p, ContDiffAt ℝ (↑(k+1:ℕ)) (F p) (s.x p))
    {A : ℝ} (hA : 0 ≤ A) (h₀ : ∀ p, normSq (F p (s.x p)) ≤ A*s.size b p)
    (hd : ∀ a : Slot, Tame s k (i+1) b (fun p => du a (F p))) :
    Tame s (k+1) i b F := by
  refine ⟨hr,?_⟩
  intro w hw
  cases w using List.reverseRecOn with
  | nil =>
    exact ⟨A,hA,fun p => (h₀ p).trans (mul_le_mul_of_nonneg_left (s.rate_size ..) hA)⟩
  | append_singleton w a =>
    simp only [List.length_append,List.length_singleton,iter_append,iter,Nat.add_assoc,
      Nat.add_comm 1 i]
    exact (hd a).bound w (by simpa using hw)

theorem zero_order (hr : ∀ p, ContDiffAt ℝ 0 (F p) (s.x p))
    {A : ℝ} (hA : 0 ≤ A) (h₀ : ∀ p, normSq (F p (s.x p)) ≤ A*s.size b p) :
    Tame s 0 i b F := by
  refine ⟨fun p => by simpa using hr p,?_⟩
  intro w hw
  simp only [nonpos_iff_eq_zero,List.length_eq_zero_iff] at hw
  subst w
  exact ⟨A,hA,fun p => (h₀ p).trans (mul_le_mul_of_nonneg_left (s.rate_size ..) hA)⟩

theorem offset (h : Tame s k i b F) (hle : i ≤ j) : Tame s k j b F := by
  refine ⟨h.reg,?_⟩
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  refine ⟨A,hA,fun p => (ha p).trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  apply mul_le_mul_of_nonneg_left _ (s.size_nonneg _ _)
  unfold Ledger.unit
  split_ifs <;> first | omega | exact le_rfl | exact s.large _

theorem add (h : Tame s k i b F) (g : Tame s k i b G) :
    Tame s k i b (fun p x => F p x + G p x) := by
  refine ⟨fun p => (h.reg p).add (g.reg p),?_⟩
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  obtain ⟨B,hB,hb⟩ := g.bound w hw
  refine ⟨2*A+2*B,by positivity,?_⟩
  intro p
  rw [iter_add (h.reg p) (g.reg p) hw]
  apply (Shell.norm_add ..).trans
  linarith only [ha p,hb p]

theorem linear (h : Tame s k i b F) (L : ℂ →L[ℝ] ℂ) :
    Tame s k i b (fun p x => L (F p x)) := by
  refine ⟨fun p => L.contDiff.contDiffAt.comp _ (h.reg p),?_⟩
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  refine ⟨‖L‖^2 * A,by positivity,?_⟩
  intro p
  rw [iter_linear L (h.reg p) hw,normSq_eq_norm_sq,mul_assoc]
  apply (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2).trans
  rw [mul_pow,← normSq_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left (ha p) (sq_nonneg _)

theorem neg (h : Tame s k i b F) : Tame s k i b (fun p x => -F p x) :=
  h.linear (-ContinuousLinearMap.id ℝ ℂ)

theorem sub (h : Tame s k i b F) (g : Tame s k i b G) :
    Tame s k i b (fun p x => F p x - G p x) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Tame s k i b F) (g : Tame s k j c G) (hk : k+(i+j) ≤ n) :
    Tame s k (i+j) (b || c) (fun p x => F p x * G p x) := by
  obtain ⟨A,hA,ha⟩ := h.uniform
  obtain ⟨B,hB,hb⟩ := g.uniform
  refine ⟨fun p => (h.reg p).mul (g.reg p),?_⟩
  intro w hw
  refine ⟨4^w.length * (A*B),by positivity,?_⟩
  intro p
  rw [mul_assoc]
  apply iter_product ((h.reg p).of_le (Nat.cast_le.mpr hw)) ((g.reg p).of_le (Nat.cast_le.mpr hw))
  intro u v huv
  apply (mul_le_mul (ha u (by omega) p) (hb v (by omega) p)
    (normSq_nonneg _) (mul_nonneg hA (s.rate_nonneg ..))).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (s.rate_mul _ _ p (by omega) (by omega)) (by positivity)

theorem zero (s : Ledger P n) (k i : ℕ) (b : Bool) : Tame s k i b (fun _ _ => 0) := by
  refine ⟨fun _ => contDiffAt_const,?_⟩
  exact fun w _ => ⟨0,le_rfl,fun p => by simp [Reference.iter_zero]⟩

theorem const (s : Ledger P n) (k i : ℕ) (c : ℂ) : Tame s k i false (fun _ _ => c) := by
  induction k generalizing i with
  | zero =>
    exact zero_order (fun _ => contDiffAt_const) (normSq_nonneg c) (fun _ => (mul_one _).ge)
  | succ k _ =>
    refine up (fun _ => contDiffAt_const) (normSq_nonneg c) (fun _ => (mul_one _).ge) ?_
    intro a
    exact (zero s k _ _).congr fun _ => Eventually.of_forall fun _ => D_const _ _ _

theorem sum {ι : Type*} (J : Finset ι) {a : ι → P → Scalar}
    (h : ∀ z ∈ J, Tame s k i b (a z)) :
    Tame s k i b (fun p x => ∑ z ∈ J, a z p x) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using zero s k i b
  | insert z J hz ih =>
    simp only [Finset.sum_insert hz]
    exact (h z (Finset.mem_insert_self ..)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

end Vacuum.Geometry.Spin.Spherical.Launch.Tame
