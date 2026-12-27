module

public import Vacuum.Analysis.AffineCommutator
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Complex.Basic

/-!
# A derivative count for the nonlinear transport commutator

Only values and derivatives at the point enter the estimates. Smoothness
is needed in a neighborhood, and the neighborhood can shrink without
affecting the constants. First-order Taylor subtraction on the velocity
is what prevents a derivative of the transported quantity being lost.
-/

@[expose] public section
noncomputable section
open Set Topology Filter

namespace Vacuum.Commutator

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {n : ℕ} {C M : ℝ}

theorem common_open {f : E → F} {g : E → G}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ n f U ∧ ContDiffOn ℝ n g U := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp ((hf.eventually (by simp)).and
    (hg.eventually (by simp)))
  exact ⟨U,ho,hx,fun _ h => (hu h).1.contDiffWithinAt,fun _ h => (hu h).2.contDiffWithinAt⟩

theorem binomial {f g : ℕ → ℝ} {B : ℝ}
    (h : ∀ i ≤ n, f i * g (n-i) ≤ B) :
    (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * f i * g (n-i)) ≤ 2^n * B := by
  have h' : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← h', Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (by positivity)

theorem point_product {f g : E → ℂ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (h : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n-i) g x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 2^n * M := by
  obtain ⟨U,ho,hx,hf',hg'⟩ := common_open hf hg
  have hh := norm_iteratedFDerivWithin_mul_le hf' hg' ho.uniqueDiffOn hx (n := n) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx] at hh
  exact hh.trans (binomial (n := n) (f := fun i => ‖iteratedFDeriv ℝ i f x‖)
    (g := fun i => ‖iteratedFDeriv ℝ i g x‖) h)

theorem point_application {f : E → F →L[ℝ] G} {g : E → F}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (h : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n-i) g x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y => f y (g y)) x‖ ≤ 2^n * M := by
  obtain ⟨U,ho,hx,hf',hg'⟩ := common_open hf hg
  have hh := norm_iteratedFDerivWithin_clm_apply hf' hg' ho.uniqueDiffOn hx (n := n) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx] at hh
  exact hh.trans (binomial (n := n) (f := fun i => ‖iteratedFDeriv ℝ i f x‖)
    (g := fun i => ‖iteratedFDeriv ℝ i g x‖) h)

/-- Bounds on all jets up to the indicated order, including the value. -/
def Bounds (n : ℕ) (f : E → F) (x : E) (C : ℝ) :=
  ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C

theorem coefficient_residual {c f : E → ℂ}
    (hc : ContDiffAt ℝ n c x) (hf : ContDiffAt ℝ n f x)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hb : Bounds n c x C)
    (h : ∀ i < n, ‖iteratedFDeriv ℝ i f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y => (c y - c x) * f y) x‖ ≤ 2^n * (C*M) := by
  apply point_product (hc.sub contDiffAt_const) hf
  intro i hi
  rcases i.eq_zero_or_pos with rfl|hp
  · simpa using (show 0 ≤ C*M from mul_nonneg hC hM)
  rw [iteratedFDeriv_sub_const_apply hp]
  exact mul_le_mul (hb i hi) (h _ (by omega)) (norm_nonneg _) hC

def remainder (X : E → E) (x y : E) :=
  X y - linearPart x (X x) (fderiv ℝ X x) y

theorem remainder_zero (X : E → E) (x : E) : remainder X x x = 0 := by
  simp [remainder,linearPart]

theorem remainder_first {X : E → E} (hx : DifferentiableAt ℝ X x) :
    fderiv ℝ (remainder X x) x = 0 := by
  have h := hx.hasFDerivAt.fun_sub (linearPart_deriv x (X x) (fderiv ℝ X x) x)
  rw [sub_self] at h
  exact h.fderiv

theorem remainder_higher {X : E → E} (hx : ContDiffAt ℝ n X x) (hn : 2 ≤ n) :
    iteratedFDeriv ℝ n (remainder X x) x = iteratedFDeriv ℝ n X x := by
  have ha := (linearPart_smooth (n := n) x (X x) (fderiv ℝ X x)).contDiffAt (x := x)
  have he : iteratedFDeriv ℝ n (linearPart x (X x) (fderiv ℝ X x)) x = 0 := by
    cases n with
    | zero => omega
    | succ k =>
      apply norm_eq_zero.mp
      rw [← norm_iteratedFDeriv_fderiv]
      simp only [funext (fun z => (linearPart_deriv x (X x) (fderiv ℝ X x) z).fderiv)]
      rw [iteratedFDeriv_const_of_ne (show k ≠ 0 by omega)]
      simp
  change iteratedFDeriv ℝ n (X - linearPart x (X x) (fderiv ℝ X x)) x = _
  rw [iteratedFDeriv_sub_apply hx ha,he,sub_zero]

theorem velocity_residual {X : E → E} {f : E → F}
    (hX : ContDiffAt ℝ n X x) (hf : ContDiffAt ℝ (n+1 : ℕ) f x)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hb : Bounds n X x C)
    (h : ∀ i < n, ‖iteratedFDeriv ℝ i f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (along (remainder X x) f) x‖ ≤ 2^n * (M*C) := by
  have hR : ContDiffAt ℝ n (remainder X x) x :=
    hX.sub (linearPart_smooth ..).contDiffAt
  have hd : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by simp)
  apply point_application hd hR
  intro i hi
  have h0 := mul_nonneg hM hC
  by_cases hi' : n-i = 0
  · rw [hi',norm_iteratedFDeriv_zero,remainder_zero,norm_zero,mul_zero]
    exact h0
  by_cases hi'' : n-i = 1
  · have hn : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hi'',norm_iteratedFDeriv_one,remainder_first (hX.differentiableAt hn),norm_zero,mul_zero]
    exact h0
  have hm : n-i ≤ n := Nat.sub_le ..
  rw [norm_iteratedFDeriv_fderiv,
      remainder_higher (hX.of_le (by exact_mod_cast hm)) (by omega)]
  exact mul_le_mul (h _ (by omega)) (hb _ hm) (norm_nonneg _) hM

end Vacuum.Commutator
