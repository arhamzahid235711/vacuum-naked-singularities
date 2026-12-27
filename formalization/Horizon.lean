import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! Algebra of the harmonic inverse in HZ and TJ.
The geometric reduction and completeness argument are not formalized. -/
namespace Vacuum
noncomputable section
def q (n : ℝ) := n*(n-2)
def electric (n : ℝ) := -(q n + 6)/2
def magnetic (n : ℝ) := (q n - 6)/2
def det (n : ℝ) := (n-3)/2 * (2*(n+1)) - 2*q n

theorem q_bound (n : ℝ) (hn : 6 ≤ n) : 24 ≤ q n := by
  unfold q
  nlinarith

theorem det_eq (n : ℝ) : det n = -(q n + 3) := by
  unfold det q
  ring

theorem spectral_gap (n : ℝ) (hn : 6 ≤ n) :
    n^2 / 4 ≤ -electric n ∧ n^2 / 4 ≤ magnetic n ∧
    n^2 / 2 ≤ -det n ∧ n / 4 ≤ (n-3)/2 := by
  rw [det_eq]
  unfold electric magnetic q
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem solve_pair (n h t : ℝ) (hn : 6 ≤ n) :
    ∃! z : ℝ × ℝ, (n-3)/2*z.1 - z.2 = h ∧
                    -2*q n*z.1 + 2*(n+1)*z.2 = t := by
  have hd : det n ≠ 0 := by
    rw [det_eq]
    linarith [q_bound n hn]
  let x := (t+2*(n+1)*h)/det n
  let y := (n-3)/2*x - h
  have hx : det n * x = t + 2*(n+1)*h := by
    unfold x
    field_simp
  refine ⟨(x,y), ?_, ?_⟩
  · change (n-3)/2*x - y = h ∧ -2*q n*x + 2*(n+1)*y = t
    unfold y
    unfold det at hx
    constructor
    · ring
    · linear_combination hx
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    change (n-3)/2*u - v = h at hu
    change -2*q n*u + 2*(n+1)*v = t at hv
    have he : det n*u = t+2*(n+1)*h := by
      unfold det
      linear_combination 2*(n+1)*hu + hv
    have heq := mul_left_cancel₀ hd (he.trans hx.symm)
    subst u
    have : v = y := by unfold y; linarith
    rw [this]

def lateFactor (n j : ℝ) (isMagnetic : Bool) :=
  (if isMagnetic then q n else -q n) - 3*(j+2)

theorem late_gap (n j : ℝ) (hn : 6 ≤ n) (hj : 1 ≤ j) (hj' : j ≤ 5) :
    n^2 / 12 ≤ lateFactor n j true ∧ n^2 / 12 ≤ -lateFactor n j false := by
  simp only [lateFactor, q, if_true, Bool.false_eq_true, if_false]
  constructor <;> nlinarith

theorem next_obstruction : lateFactor 6 6 true = 0 := by
  norm_num [lateFactor, q]

-- General coefficient in (rec) with the alternating sign removed.
-- h = i-k. Powers from the geometric series and their first two derivatives.
def unsignedCoeff (n h k : ℝ) :=
  (k*(k-1) + k*(3*(h+2)+4*(h+1)) + (n-6)*(h+1) +
   15*(h+2)*(h+1)/2) / (h+k+1)

theorem coefficient_lower (n : ℝ) (hn : 6 ≤ n) (h k : ℕ) :
    n / ((h : ℝ)+k+1) ≤ unsignedCoeff n h k := by
  unfold unsignedCoeff
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hk : 0 ≤ (k : ℝ)*((k : ℝ)-1) := by
    cases k with
    | zero => norm_num
    | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have he : 0 ≤ (n-6)*h := mul_nonneg (by linarith) (by positivity)
  have hp : 0 ≤ (k : ℝ)*(3*((h : ℝ)+2)+4*((h : ℝ)+1)) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) h]
end
end Vacuum
