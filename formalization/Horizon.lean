import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

def bAbs (n : ℝ) (i k : ℕ) := unsignedCoeff n (↑(i-k : ℕ)) k

theorem bAbs_lower (n : ℝ) (hn : 6 ≤ n) {i k j : ℕ}
    (hk : k ≤ i) (hi : i < j) : n / (j : ℝ) ≤ bAbs n i k := by
  refine le_trans ?_ (coefficient_lower n hn (i-k) k)
  apply div_le_div_of_nonneg_left (by linarith) (by positivity)
  rw [Nat.cast_sub hk]
  have ha : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  linarith

theorem cancel_parity {i k : ℕ} (hk : k ≤ i) :
    (-1 : ℝ)^i * (-1)^(i-k) = (-1)^k := by
  rw [← pow_add, show i+(i-k)=2*(i-k)+k by omega, pow_add, pow_mul]
  norm_num

-- z i = I_i / I_0 until i=j, and z j = -Y_j(2)/I_0.
-- Using the negated output makes the denominator rule uniform.
def denominator (j i : ℕ) : ℝ := ↑(max 1 (j-1-i))

theorem terminal_growth (n : ℝ) (hn : 6 ≤ n) (j : ℕ) (hj : 0 < j)
    (z : ℕ → ℝ) (hzero : z 0 = 1)
    (hrec : ∀ i, i < j →
       z (i+1) = (∑ k ∈ Finset.range (i+1), (-1 : ℝ)^(i-k) * bAbs n i k * z k) /
                   (-(denominator j i))) :
    (n/(j : ℝ)^2)^j ≤ (-1 : ℝ)^j * z j := by
  have nj : 0 < (j : ℝ) := by exact_mod_cast hj
  have nn : 0 < n := by linarith
  have all : ∀ m, m ≤ j → (n/(j : ℝ)^2)^m ≤ (-1 : ℝ)^m * z m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      cases m with
      | zero => simp [hzero]
      | succ i =>
        have hi : i < j := hm
        have hd : 0 < denominator j i := by
          unfold denominator
          have : 0 < max 1 (j-1-i) := by omega
          exact_mod_cast this
        have hd' : denominator j i ≤ (j : ℝ) := by
          unfold denominator
          have : max 1 (j-1-i) ≤ j := by omega
          exact_mod_cast this
        have hpos (k : ℕ) (hk : k ∈ Finset.range (i+1)) :
            0 ≤ bAbs n i k * ((-1 : ℝ)^k * z k) := by
          have hki := Finset.mem_range.mp hk
          exact mul_nonneg (le_trans (by positivity) (bAbs_lower n hn (by omega) hi))
            (le_trans (by positivity) (ih k hki (by omega)))
        have hdiag : bAbs n i i * ((-1 : ℝ)^i * z i) ≤
            ∑ k ∈ Finset.range (i+1), bAbs n i k * ((-1 : ℝ)^k * z k) :=
          Finset.single_le_sum hpos (Finset.mem_range.mpr (by omega))
        have hs : (-1 : ℝ)^(i+1)*z (i+1) =
            (∑ k ∈ Finset.range (i+1), bAbs n i k * ((-1 : ℝ)^k * z k)) /
              denominator j i := by
          rw [hrec i hi, pow_succ, mul_neg_one, div_neg, neg_mul_neg, ← mul_div_assoc,
            Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          rw [← mul_assoc, ← mul_assoc, cancel_parity hki]
          ring
        rw [hs]
        apply (le_div_iff₀ hd).mpr
        refine le_trans ?_ hdiag
        calc
          _ ≤ (n/(j : ℝ)^2)^(i+1)*j := mul_le_mul_of_nonneg_left hd' (by positivity)
          _ = n/(j : ℝ) * (n/(j : ℝ)^2)^i := by
            rw [pow_succ]
            field_simp
            ring
          _ ≤ _ := mul_le_mul (bAbs_lower n hn (le_refl i) hi)
              (ih i (by omega) (by omega)) (by positivity)
              (le_trans (by positivity) (bAbs_lower n hn (le_refl i) hi))
  exact all j le_rfl

#print axioms terminal_growth
#print axioms spectral_gap
#print axioms solve_pair
#print axioms late_gap
end
end Vacuum
