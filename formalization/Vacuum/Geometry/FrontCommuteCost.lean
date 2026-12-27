module

public import Vacuum.Geometry.FrontCommutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The angular energy production admits a uniform estimate by the
full conormal source norm and tame products. All quantities are
evaluated in a unit square. No enlarged shift norm is charged. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology

def bracketRate (n : ℕ) (q : Pair) (x : Vec) :=
  sumSq n q.1 x * sumSq (low n) q.2 x + sumSq (low n) q.1 x * sumSq n q.2 x

def fullRate (n p : ℕ) (β : ℝ) (E : Tetrad) (F : Scalar) (x : Vec) :=
  sumSq n (reduced p E F) x + bracketRate n (shift E 2,F) x +
    bracketRate n (shift E 3,F) x + β * sumSq n F x

variable {K : Set Vec} {x : Vec} {n : ℕ} {I : List Direction} {F : Scalar}
    {β : ℝ} {E : Tetrad}

theorem bracket_nonneg (n : ℕ) (q : Pair) (x : Vec) : 0 ≤ bracketRate n q x :=
  add_nonneg (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..))
    (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..))

theorem joint_budget (m : ℝ) (i : Slot) (hi : I.length ≤ n)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Budget (pairTest n) K (bracketRate n) (error I m i) := by
  have hj : Joint n (error I m i) := by
    apply (error_joint I m i).extend
    · intro q x _ h
      exact ⟨h.1.of_le (Nat.cast_le.mpr hi),h.2.of_le (Nat.cast_le.mpr (by omega))⟩
    · exact fun _ h => Span.basic (joint_raise h hi)
  apply hj.budget hc hk (bracket_nonneg n)
  rintro _ ⟨A,B,hA,hB,ht,rfl⟩ q x
  rw [normSq_mul,bracketRate]
  rcases low_split ht with ha|hb
  · exact (mul_le_mul (sumSq_ge ha _ _) (sumSq_ge hB _ _) (normSq_nonneg _)
      (sumSq_nonneg ..)).trans (le_add_of_nonneg_left
        (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)))
  · exact (mul_le_mul (sumSq_ge hA _ _) (sumSq_ge hb _ _) (normSq_nonneg _)
      (sumSq_nonneg ..)).trans (le_add_of_nonneg_right
        (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)))

theorem turn_budget (m : ℝ) (hi : I.length ≤ n) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Budget (Transfer.finiteTest n) K (sumSq n) (turns I m) := by
  have hp : Transfer.ToPlain n (turns I m) := Transfer.to_plain (J:=[]) m (by simpa using hi)
  apply hp.budget hc hk (sumSq_nonneg n)
  rintro _ ⟨J,hJ,rfl⟩ q x
  exact sumSq_ge hJ q x

theorem three_cost (a b c : ℂ) {A B C d e f : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : normSq a ≤ A*d) (hb : normSq b ≤ B*e) (hc : normSq c ≤ C*f) :
    normSq (a+b+c) ≤ 4*(A+B+C)*(d+e+f) := by
  have ht : normSq (a+b+c) ≤ 4 * (A*d+B*e+C*f) := by
    linarith only [ha,hb,hc,Shell.norm_add (a+b) c,Shell.norm_add a b,normSq_nonneg c]
  refine ht.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hp := mul_nonneg hA (add_nonneg he hf)
  have hq := mul_nonneg hB (add_nonneg hd hf)
  have hr := mul_nonneg hC (add_nonneg hd he)
  linarith only [hp,hq,hr]

theorem commuted_bill (p : ℕ) (m : ℝ) (hi : I.length ≤ n)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) E F x, 0 ≤ β → x ∈ K →
      ContDiffAt ℝ n (E 1) x → ContDiffAt ℝ (↑(n+1:ℕ)) F x →
      E 1 x 0 = 0 → E 1 x 1 = 1 →
      bill p β E (turns I m F) x ≤ C * fullRate n p β E F x := by
  obtain ⟨A,hA,h₁⟩ := turn_budget m hi hc hk
  obtain ⟨B,hB,h₂⟩ := joint_budget m 2 hi hc hk
  obtain ⟨C,hC,h₃⟩ := joint_budget m 3 hi hc hk
  let R := 16 * 2 ^ (2*p+2) * (4*(A+B+C))
  let S := 2 ^ (2*p+1) * A
  have hR : 0 ≤ R := by unfold R; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  refine ⟨R+S,add_nonneg hR hS,?_⟩
  intro β E F x hb hx he hf hu hv
  have h := three_cost _ _ _ hA hB hC (sumSq_nonneg ..) (bracket_nonneg ..) (bracket_nonneg ..)
    (h₁ (reduced p E F) x hx (reduced_reg p (hk hx) he hf))
    (h₂ (shift E 2,F) x hx ⟨shift_reg he 2,hf⟩)
    (h₃ (shift E 3,F) x hx ⟨shift_reg he 3,hf⟩)
  rw [bill,reduced_eq p _ hu hv,commute p m (hk hx) hi he hf,fullRate]
  let T := sumSq n (reduced p E F) x + bracketRate n (shift E 2,F) x +
    bracketRate n (shift E 3,F) x
  have hT : 0 ≤ T := add_nonneg (add_nonneg (sumSq_nonneg ..) (bracket_nonneg ..)) (bracket_nonneg ..)
  have ht := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 16 * 2 ^ (2*p+2))
  have hf' := h₁ F x hx (hf.of_le (Nat.cast_le.mpr (Nat.le_succ _)))
  have hs := mul_le_mul_of_nonneg_left hf' (by positivity : (0:ℝ) ≤ β * 2 ^ (2*p+1))
  apply (add_le_add ht hs).trans
  have hr : 0 ≤ R * (β * sumSq n F x) := mul_nonneg hR (mul_nonneg hb (sumSq_nonneg ..))
  have hq := mul_nonneg hS hT
  unfold R S T at *
  linarith only [hr,hq]

end Vacuum.Geometry.Spin.Spherical.Round.Front
