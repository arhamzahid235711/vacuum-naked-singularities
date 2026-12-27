module

public import Vacuum.Geometry.CollarTame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Composition of ordinary collar data with a shifted affine clock,
without a pointwise high derivative bound on that clock. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {P : Type*} {n k : ℕ} {s : Ledger P n} {b : Bool}
  {Y : P → Vec} {F G : P → Scalar} {φ : P → Vec → Vec}

structure OrdinaryPrice (s : Ledger P n) (Y : P → Vec) (k : ℕ) (b : Bool) (F : P → Scalar) :
    Prop where
  reg : ∀ p, ContDiffAt ℝ k (F p) (Y p)
  bound : ∀ w : List Slot, w.length ≤ k → ∃ A : ℝ, 0 ≤ A ∧
    ∀ p, normSq (jetC w (F p) (Y p)) ≤ A*s.size b p

structure Substitution (s : Ledger P n) (Y : P → Vec) (k : ℕ) (φ : P → Vec → Vec) : Prop where
  source : ∀ p, φ p (s.x p) = Y p
  reg : ∀ p, ContDiffAt ℝ k (φ p) (s.x p)
  tame : ∀ i, Tame s k 0 false (fun p x => (↑(φ p x i) : ℂ))

theorem Substitution.restrict {l : ℕ} (h : Substitution s Y k φ) (hl : l ≤ k) :
    Substitution s Y l φ :=
  ⟨h.source,fun p => (h.reg p).of_le (Nat.cast_le.mpr hl),fun i => (h.tame i).of_le hl⟩

namespace OrdinaryPrice

theorem der (h : OrdinaryPrice s Y (k+1) b F) (i : Slot) :
    OrdinaryPrice s Y k b (fun p => D (axis i) (F p)) := by
  refine ⟨fun p => D_regular _ (h.reg p) (by simp),?_⟩
  intro w hw
  simpa only [jetC_snoc] using h.bound (w++[i]) (by simpa)

theorem upper (h : OrdinaryPrice s Y k b F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p, normSq (F p (Y p)) ≤ A*s.size b p :=
  h.bound [] (Nat.zero_le _)

theorem basic (h : Close s.toTable k F G) :
    OrdinaryPrice s s.x k false F := by
  refine ⟨h.first,?_⟩
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  exact ⟨A^2,by positivity,fun p => by
    rw [normSq_eq_norm_sq,show s.size false p = 1 from rfl,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha p).1 2⟩

theorem small (h : Close s.toTable k F (fun _ _ => 0)) :
    OrdinaryPrice s s.x k true F := by
  refine ⟨h.first,?_⟩
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  have h0 (w : List Slot) : jetC w (fun _ => 0) = fun _ => 0 := by
    induction w with
    | nil => rfl
    | cons i w ih => funext x; simp only [jetC,ih,D_const]
  refine ⟨A^2,by positivity,?_⟩
  intro p
  rw [normSq_eq_norm_sq,show s.size true p = (s.e p)^2 from rfl,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [h0,sub_zero] using (ha p).2.2) 2

theorem chain_rule {f : Scalar} {Φ : Vec → Vec} {x : Vec}
    (hf : DifferentiableAt ℝ f (Φ x)) (hp : DifferentiableAt ℝ Φ x) (a : Slot) :
    du a (f ∘ Φ) x =
      ∑ i : Slot, du a (fun y => (↑(Φ y i) : ℂ)) x * D (axis i) f (Φ x) := by
  have he (u : Vec) : D u f (Φ x) = ∑ i, (↑(u i) : ℂ) * D (axis i) f (Φ x) := by
    have hh := congrArg (fderiv ℝ f (Φ x)) (vec_expand u)
    simpa only [D,map_sum,map_smul,Complex.real_smul] using hh.symm
  rw [du,D_comp _ hf hp,he]
  apply Finset.sum_congr rfl
  intro i _
  rw [Lie.D_pi _ hp,du,D_ofReal (differentiableAt_pi.mp hp i)]

theorem compose (h : OrdinaryPrice s Y k b F) (a : Substitution s Y k φ) (hk : k ≤ n) :
    Tame s k 0 b (fun p => F p ∘ φ p) := by
  induction k generalizing F with
  | zero =>
    obtain ⟨A,hA,ha⟩ := h.upper
    refine Tame.zero_order ?_ hA ?_
    · intro p
      have hd := h.reg p
      rw [← a.source p] at hd
      simpa using hd.comp _ (a.reg p)
    exact fun p => by rw [Function.comp_apply,a.source]; exact ha p
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := h.upper
    have hr (p : P) : ContDiffAt ℝ (↑(k+1:ℕ)) (F p) (φ p (s.x p)) := by
      rw [a.source]; exact h.reg _
    refine Tame.up (fun p => (hr p).comp _ (a.reg p)) hA
      (fun p => by rw [Function.comp_apply,a.source]; exact ha p) ?_
    intro d
    have h₁ := fun i => ih (h.der i) (a.restrict (Nat.le_succ k)) (by omega)
    have h₂ (i : Slot) := ((a.tame i).step d).mul (h₁ i) (by omega)
    have hh := Tame.sum Finset.univ
      (a:=fun i p x => du d (fun y => (↑(φ p y i) : ℂ)) x * (D (axis i) (F p) ∘ φ p) x)
      (fun i _ => h₂ i)
    apply hh.congr
    intro p
    have hc := (a.reg p).continuousAt
    filter_upwards [hc.eventually ((hr p).eventually (by simp)),
      (a.reg p).eventually (by simp)] with x hx hx'
    exact chain_rule (hx.differentiableAt (by simp)) (hx'.differentiableAt (by simp)) d

end OrdinaryPrice
end Vacuum.Geometry.Spin.Spherical.Launch
