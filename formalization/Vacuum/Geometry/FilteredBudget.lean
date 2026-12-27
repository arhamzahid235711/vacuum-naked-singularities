module

public import Vacuum.Geometry.CorrectedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A filtration estimate with actual shell weights, for arbitrary finite
families of input components and any intermediate increasing weights.
This includes both (7) and the different weighting of the row errors.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex Set Shell

def curvatureWeight (s : ℝ) (h : ℕ) :=
  if h=0 then power s else if h=1 then 1 else singular s

def equationWeight (s : ℝ) (h : ℕ) :=
  if h=0 then power s else 1

structure Allowed (s : ℝ) (w : ℕ → ℝ) : Prop where
  mono : Monotone w
  lower : ∀ i, power s ≤ w i
  upper : ∀ i, w i ≤ singular s

variable {s : ℝ} {w : ℕ → ℝ} {x : Vec}

theorem curvature_allowed (hs : Band s) : Allowed s (curvatureWeight s) := by
  have hk := hs.pow_upper.trans hs.unit
  have hl := hs.strong
  constructor
  · intro i j hij
    unfold curvatureWeight
    split_ifs <;> first | omega | linarith
  · intro i
    unfold curvatureWeight
    split_ifs <;> linarith
  · intro i
    unfold curvatureWeight
    split_ifs <;> linarith

theorem equation_allowed (hs : Band s) : Allowed s (equationWeight s) := by
  have hk := hs.pow_upper.trans hs.unit
  have hl := hs.strong
  constructor
  · intro i j hij
    unfold equationWeight
    split_ifs <;> first | omega | linarith
  · intro i
    unfold equationWeight
    split_ifs <;> linarith
  · intro i
    unfold equationWeight
    split_ifs <;> linarith

theorem Allowed.nonneg (h : Allowed s w) (i : ℕ) : 0 ≤ w i :=
  (Band.pow_nonneg s).trans (h.lower i)

theorem sq_singular_power (hs : Band s) : singular s * s^2 ≤ power s := by
  rw [singular,← sq_abs s,← Real.rpow_natCast,← Real.rpow_add hs.pos]
  unfold power
  exact Real.rpow_le_rpow_of_exponent_ge hs.pos hs.unit (by norm_num)

theorem Allowed.leak (hv : x 1 ∈ Icc (1:ℝ) 2) (hs : Band (x 0/x 1))
    (h : Allowed (x 0/x 1) w) (i j : ℕ) :
    w i * (x 0^2)^(i-j) ≤ 4^i*w j := by
  by_cases hi : i ≤ j
  · rw [Nat.sub_eq_zero_of_le hi,pow_zero,mul_one]
    exact (h.mono hi).trans (le_mul_of_one_le_left (h.nonneg j) (one_le_pow₀ (by norm_num)))
  have ht : x 0^2 ≤ 4 * (x 0/x 1)^2 := by
    have he : x 0^2 = x 1^2*(x 0/x 1)^2 := by
      rw [← mul_pow,mul_div_cancel₀ _ (by linarith [hv.1])]
    rw [he]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hv.1,hv.2]) (sq_nonneg _)
  have hc : (x 0 ^ 2)^(i-j) ≤ 4^i*(x 0/x 1)^2 := by
    apply (pow_le_pow_left₀ (sq_nonneg _) ht (i-j)).trans
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le i j))
      (pow_le_of_le_one (sq_nonneg _) hs.sq_upper (by omega))
      (by positivity) (by positivity)
  calc
    _ ≤ singular (x 0/x 1) * (4^i*(x 0/x 1)^2) :=
      mul_le_mul (h.upper i) hc (by positivity) (by linarith [hs.strong])
    _ ≤ 4^i * w j := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((sq_singular_power hs).trans (h.lower j)) (by positivity)

namespace Inputs

variable {Q ι : Type*} [Fintype ι] (J : Inputs Q ι)
  {K : Set Vec} {n h : ℕ} {f : Family Q}

def graded (n h : ℕ) (q : Q) (x : Vec) :=
  ∑ i, (x 0^2)^(h-J.grade i) * sumSq n (J.field i q) x

def total (w : ℕ → ℝ) (n : ℕ) (q : Q) (x : Vec) :=
  ∑ i, w (J.grade i) * sumSq n (J.field i q) x

theorem graded_nonneg (n h : ℕ) (q : Q) (x : Vec) : 0 ≤ J.graded n h q x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sumSq_nonneg ..)

theorem graded_estimate (hf : Level J.scale n h f) (hc : IsCompact K) (hk : K ⊆ patch) :
    Budget (J.regular n) K (J.graded n h) f := by
  apply hf.budget hc hk (J.graded_nonneg n h)
  rintro _ ⟨i,I,hI,rfl⟩ q x
  simp only [weight,U,normSq_mul,map_pow,normSq_ofReal,← sq]
  apply (mul_le_mul_of_nonneg_left (sumSq_ge hI (J.field i q) x) (by positivity)).trans
  exact Finset.single_le_sum
    (f:=fun j => (x 0^2)^(h-J.grade j)*sumSq n (J.field j q) x)
    (fun _ _ => mul_nonneg (by positivity) (sumSq_nonneg ..)) (Finset.mem_univ i)

theorem graded_le (n h : ℕ) (q : Q) (hv : x 1 ∈ Icc (1:ℝ) 2)
    (hs : Band (x 0/x 1)) (hw : Allowed (x 0/x 1) w) :
    w h * J.graded n h q x ≤ 4^h*J.total w n q x := by
  rw [graded,total,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw.leak hv hs h _) (sumSq_nonneg ..)

theorem weighted (hf : Level J.scale n h f) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q x, x ∈ K → J.regular n q x → x 1 ∈ Icc (1:ℝ) 2 →
      Band (x 0/x 1) → ∀ w, Allowed (x 0/x 1) w →
      w h * normSq (f q x) ≤ C * J.total w n q x := by
  obtain ⟨C,hC,hd⟩ := J.graded_estimate hf hc hk
  refine ⟨C*4^h,by positivity,fun q x hx hr hv hs w hw => ?_⟩
  apply (mul_le_mul_of_nonneg_left (hd q x hx hr) (hw.nonneg h)).trans
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (J.graded_le n h q hv hs hw) hC

end Inputs
end Vacuum.Geometry.Spin.Spherical.Calc
