module

public import Vacuum.Geometry.ConormalSpan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Derivative and divisibility rules for powers of the signed defining
function. A finite expansion on the patch yields an actual uniform
bound on every compact chart, with a constant independent of the input.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set
open scoped Topology

variable {Q : Type*} {R : Test Q} {A : Atoms Q} {f : Family Q} {k l : ℕ}

def weight (k : ℕ) (f : Family Q) (q : Q) (x : Vec) := U x ^ k * f q x

theorem weight_zero (f : Family Q) : weight 0 f = f := by
  funext q x
  simp [weight]

theorem weight_succ (k : ℕ) (f : Family Q) (q : Q) (x : Vec) :
    U x * weight k f q x = weight (k+1) f q x := by
  simp only [weight,pow_succ]; ring

theorem DiffOn.weighted (hf : DiffOn R f) (k : ℕ) : DiffOn R (weight k f) :=
  fun q x hx hr => ((coeff.front.pow k).diff hx).fun_mul (hf q x hx hr)

theorem du_pow (k : ℕ) (i : Slot) (x : Vec) :
    du i (fun y => U y^k) x = (if i=0 then (k:ℂ) else 0) * U x^k := by
  induction k with
  | zero => simp [du,D_const]
  | succ k ih =>
    have hx : DifferentiableAt ℝ (fun y => U y ^ k) x :=
      ((U_reg x 1).pow k).differentiableAt one_ne_zero
    have hu := du_U i x
    unfold du at *
    simp only [pow_succ]
    rw [D_product hx (U_diff x),ih,hu]
    by_cases hi : i=0 <;> simp [hi]
    ring

theorem du_weight {q : Q} {x : Vec} (hx : x ∈ patch) (hf : DifferentiableAt ℝ (f q) x)
    (k : ℕ) (i : Slot) :
    du i (weight k f q) x =
      (if i=0 then (k:ℂ) else 0) * weight k f q x + weight k (fun b => du i (f b)) q x := by
  have h := du_pow k i x
  unfold du weight at *
  rw [D_product ((coeff.front.pow k).diff hx) hf,h]
  ring

theorem Span.more_weight (h : Span R A (weight k f)) (hle : k ≤ l) :
    Span R A (weight l f) := by
  apply (h.mul (coeff.front.pow (l-k))).congr
  intro q x
  simp only [weight,← mul_assoc,← pow_add,Nat.sub_add_cancel hle]

theorem Span.scaled (h : Span R A f) (k : ℕ) : Span R A (weight k f) :=
  h.mul (coeff.front.pow k)

theorem Span.u_extend {P : Atoms Q} (h : Span R A f)
    (hb : ∀ g, A g → Span R P (fun q x => U x * g q x)) :
    Span R P (fun q x => U x * f q x) := by
  induction h with
  | basic he => exact hb _ he
  | zero => exact zero.congr (by simp)
  | add _ _ a b => exact (a.add b).congr (fun _ _ => (mul_add ..).symm)
  | mul hc _ a => exact (a.mul hc).congr (fun _ _ => mul_left_comm ..)
  | eq _ he a => exact a.eq fun q x hx hr => congrArg (_ * ·) (he q x hx hr)

def Bound (R : Test Q) (K : Set Vec) (e : Q → Vec → ℝ) (f : Family Q) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q x, x ∈ K → R q x → ‖f q x‖ ≤ C * e q x

theorem Span.bound (h : Span R A f) {K : Set Vec} (hc : IsCompact K)
    (hp : K ⊆ patch) {e : Q → Vec → ℝ} (hb : ∀ g, A g → Bound R K e g) :
    Bound R K e f := by
  induction h with
  | basic he => exact hb _ he
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ => by simp⟩
  | add _ _ a b =>
    obtain ⟨C,hC,hf⟩ := a
    obtain ⟨D,hD,hg⟩ := b
    refine ⟨C+D,add_nonneg hC hD,fun q x hx hr => ?_⟩
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add (hf q x hx hr) (hg q x hx hr))
  | @mul a g ha _ h =>
    obtain ⟨C,hC,hf⟩ := h
    have hcont : ContinuousOn a K :=
      fun x hx => (ha x (hp hx)).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hcont
    refine ⟨|B| * C,mul_nonneg (abs_nonneg _) hC,fun q x hx hr => ?_⟩
    rw [norm_mul,mul_assoc]
    exact mul_le_mul ((hB x hx).trans (le_abs_self B)) (hf q x hx hr) (norm_nonneg _)
      (abs_nonneg _)
  | eq _ he h =>
    obtain ⟨C,hC,hf⟩ := h
    refine ⟨C,hC,fun q x hx hr => ?_⟩
    rw [← he q x (hp hx) hr]
    exact hf q x hx hr

end Vacuum.Geometry.Spin.Spherical.Calc
