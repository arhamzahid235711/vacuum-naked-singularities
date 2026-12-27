module

public import Vacuum.Geometry.LaunchTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tame calculus for the shift at the outer initial collar. Products
of differentiated fields have at most one high derivative. The order
offset records a derivative already spent, for example on ∂f. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

structure Ledger (P : Type*) (n : ℕ) extends Table P where
  high : P → ℝ
  large : ∀ p, 1 ≤ high p

variable {P : Type*} {n k l i j : ℕ} {s : Ledger P n} {b c : Bool}
  {F G : P → Scalar}

namespace Ledger

def size (s : Ledger P n) (b : Bool) (p : P) := if b then (s.e p)^2 else 1

def unit (s : Ledger P n) (l : ℕ) (p : P) := if l ≤ low n then 1 else s.high p

def rate (s : Ledger P n) (b : Bool) (l : ℕ) (p : P) := s.size b p * s.unit l p

variable (s)

theorem size_nonneg (b : Bool) (p : P) : 0 ≤ s.size b p := by
  cases b <;> simp [size,sq_nonneg]

theorem size_bound (b : Bool) (p : P) : s.size b p ≤ 1 := by
  cases b
  · exact le_rfl
  exact (pow_le_pow_left₀ (s.pos p) (s.small p) 2).trans_eq (one_pow _)

theorem size_product (b c : Bool) (p : P) : s.size b p * s.size c p ≤ s.size (b || c) p := by
  cases b
  · exact (one_mul _).le
  exact mul_le_of_le_one_right (s.size_nonneg _ _) (s.size_bound _ _)

theorem unit_large (l : ℕ) (p : P) : 1 ≤ s.unit l p := by
  unfold unit
  split_ifs
  · exact le_rfl
  exact s.large _

theorem unit_le (l : ℕ) (p : P) : s.unit l p ≤ s.high p := by
  unfold unit
  split_ifs
  · exact s.large _
  exact le_rfl

theorem unit_mul (p : P) (h : i+j ≤ l) (hl : l ≤ n) :
    s.unit i p * s.unit j p ≤ s.unit l p := by
  have hn := s.large p
  unfold unit low
  split_ifs <;> first | omega | simp [hn]

theorem rate_nonneg (b : Bool) (l : ℕ) (p : P) : 0 ≤ s.rate b l p :=
  mul_nonneg (s.size_nonneg _ _) (zero_le_one.trans (s.unit_large _ _))

theorem rate_size (b : Bool) (l : ℕ) (p : P) : s.size b p ≤ s.rate b l p :=
  le_mul_of_one_le_right (s.size_nonneg _ _) (s.unit_large _ _)

theorem rate_high (b : Bool) (l : ℕ) (p : P) : s.rate b l p ≤ s.size b p * s.high p :=
  mul_le_mul_of_nonneg_left (s.unit_le ..) (s.size_nonneg ..)

theorem rate_mul (b c : Bool) (p : P) (h : i+j ≤ l) (hl : l ≤ n) :
    s.rate b i p * s.rate c j p ≤ s.rate (b || c) l p := by
  unfold rate
  rw [mul_mul_mul_comm]
  exact mul_le_mul (s.size_product ..) (s.unit_mul p h hl)
    (mul_nonneg (zero_le_one.trans (s.unit_large ..)) (zero_le_one.trans (s.unit_large ..)))
    (s.size_nonneg ..)

end Ledger

structure Tame (s : Ledger P n) (k i : ℕ) (b : Bool) (F : P → Scalar) : Prop where
  reg : ∀ p, ContDiffAt ℝ k (F p) (s.x p)
  bound : ∀ w : List Slot, w.length ≤ k → ∃ A : ℝ, 0 ≤ A ∧
    ∀ p, normSq (iter w (F p) (s.x p)) ≤ A*s.rate b (w.length+i) p

namespace Tame

theorem uniform (h : Tame s k i b F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : List Slot, w.length ≤ k →
      ∀ p, normSq (iter w (F p) (s.x p)) ≤ A*s.rate b (w.length+i) p := by
  choose C hC hc using fun w : {w // w ∈ bundle k} => h.bound w.val ((mem_bundle _ _).mp w.property)
  obtain ⟨A,hA⟩ := Finite.exists_le C
  refine ⟨|A|,abs_nonneg _,?_⟩
  intro w hw p
  let v : {w // w ∈ bundle k} := ⟨w,(mem_bundle _ _).mpr hw⟩
  exact (hc v p).trans (mul_le_mul_of_nonneg_right ((hA v).trans (le_abs_self _))
    (s.rate_nonneg ..))

theorem price (h : Tame s k i b F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p, sumSq k (F p) (s.x p) ≤ A * (s.size b p * s.high p) := by
  obtain ⟨A,hA,ha⟩ := h.uniform
  refine ⟨(bundle k).card*A,by positivity,?_⟩
  intro p
  rw [sumSq,mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun w hw => (ha w ((mem_bundle _ _).mp hw) p).trans
    (mul_le_mul_of_nonneg_left (s.rate_high ..) hA)

theorem of_le (h : Tame s k i b F) (hl : l ≤ k) : Tame s l i b F :=
  ⟨fun p => (h.reg p).of_le (Nat.cast_le.mpr hl),fun w hw => h.bound w (hw.trans hl)⟩

theorem congr (h : Tame s k i b F) (he : ∀ p, G p =ᶠ[𝓝 (s.x p)] F p) :
    Tame s k i b G := by
  refine ⟨fun p => (h.reg p).congr_of_eventuallyEq (he p),?_⟩
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  exact ⟨A,hA,fun p => by rw [iter_congr (he p)]; exact ha p⟩

theorem forget (h : Tame s k i b F) : Tame s k i false F := by
  refine ⟨h.reg,?_⟩
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  refine ⟨A,hA,fun p => (ha p).trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  exact mul_le_mul_of_nonneg_right (s.size_bound b p) (zero_le_one.trans (s.unit_large ..))

theorem step (h : Tame s (k+1) i b F) (a : Slot) :
    Tame s k (i+1) b (fun p => du a (F p)) := by
  refine ⟨fun p => du_reg (h.reg p) _,?_⟩
  intro w hw
  simpa only [List.length_append,List.length_singleton,iter_append,show ∀ f, iter [a] f = du a f
    from fun _ => rfl, Nat.add_assoc,Nat.add_comm 1 i] using h.bound (w++[a]) (by simpa)

end Tame
end Vacuum.Geometry.Spin.Spherical.Launch
