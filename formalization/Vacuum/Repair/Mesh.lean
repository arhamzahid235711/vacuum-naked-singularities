module

public import Vacuum.Repair.OneStep

/-!
# Two time orientations and propagation along a finite mesh
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

structure Mesh where
  τ : ℝ
  s : ℝ
  pos : 0 < τ
  small : τ ≤ 1
  speed : |s| ≤ 1

namespace Mesh

def step (μ : Mesh) := μ.τ ^ 2

def time (μ : Mesh) (n : ℕ) := n * μ.step

lemma step_pos (μ : Mesh) : 0 < μ.step := pow_pos μ.pos _

lemma step_small (μ : Mesh) : μ.step ≤ 1 := by
  unfold step
  nlinarith [μ.small,μ.pos]

@[simp] lemma time_zero (μ : Mesh) : μ.time 0 = 0 := by simp [time]

lemma time_succ (μ : Mesh) (n : ℕ) : μ.time (n+1) = μ.time n + μ.step := by
  simp [time,add_mul]

lemma monotone (μ : Mesh) : Monotone μ.time :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) μ.step_pos.le

lemma positive (μ : Mesh) (n : ℕ) : 0 ≤ μ.time n :=
  mul_nonneg (Nat.cast_nonneg _) μ.step_pos.le

lemma decrease (μ : Mesh) {n : ℕ} {T : ℝ} (h : μ.time (n+1) ≤ T) : μ.time n ≤ T :=
  (μ.monotone (Nat.le_succ _)).trans h

lemma growth (μ : Mesh) {A B S : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ)
    (hs : S ≤ Real.exp (A*μ.time n)*B) :
    (1+A*μ.τ^2)*S ≤ Real.exp (A*μ.time (n+1))*B := by
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+A*μ.τ^2)).trans
  rw [time_succ,add_comm (μ.time n),mul_add,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _)
    (mul_nonneg (Real.exp_pos _).le hB)

end Mesh

variable {ι : Type*} [Fintype ι] {m : ℕ} {R r M T : ℝ} {U : Field ι}

namespace Law
open Batch
variable (L : Law ι r)

def path (R : ℝ) (U : Field ι) (μ : Mesh) : ℕ → Field ι
  | 0 => U
  | n+1 => L.update R μ.τ μ.s (path R U μ n)

@[simp] lemma path_zero (R : ℝ) (U : Field ι) (μ : Mesh) : L.path R U μ 0 = U := rfl

lemma path_succ (R : ℝ) (U : Field ι) (μ : Mesh) (n : ℕ) :
    L.path R U μ (n+1) = L.update R μ.τ μ.s (L.path R U μ n) := rfl

def rate (m : ℕ) (R M : ℝ) : ℝ := by
  classical
  exact if h : 7 ≤ m ∧ 0 < R then (L.growth h.1 h.2 M).choose else 0

lemma rate_nonneg (m : ℕ) (R M : ℝ) : 0 ≤ L.rate m R M := by
  unfold rate
  split
  · rename_i h
    exact (L.growth h.1 h.2 M).choose_spec.1
  exact le_rfl

lemma progress (hm : 7 ≤ m) (hR : 0 < R) (μ : Mesh)
    (hs : Slice R U) (hr : ∀ x, ‖atPoint U x‖ ≤ r)
    (hl : ∀ w : Word, w.length+3 ≤ m → ∀ i x, |jet w (U i) x| ≤ M) :
    size m (L.update R μ.τ μ.s U) ≤ (1+L.rate m R M*μ.τ^2)*size m U := by
  rw [rate,dite_eq_left ⟨hm,hR⟩]
  exact (L.growth hm hR M).choose_spec.2
    ⟨U,μ.τ,μ.pos,μ.small,hs,hr,hl⟩ μ.s μ.speed

def factor (m : ℕ) (R M T : ℝ) := Real.exp (L.rate m R M*T)

lemma factor_positive (m : ℕ) (R M T : ℝ) : 0 < L.factor m R M T := Real.exp_pos _

@[simp] lemma factor_zero (m : ℕ) (R M : ℝ) : L.factor m R M 0 = 1 := by simp [factor]

lemma factor_bound {t : ℝ} (m : ℕ) (R M : ℝ) (ht : t ≤ T) :
    L.factor m R M t ≤ L.factor m R M T :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (L.rate_nonneg _ _ _))

end Law

end Wave
end Vacuum.Repair
