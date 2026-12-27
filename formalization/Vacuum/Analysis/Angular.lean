module

public import Vacuum.Analysis.Damping
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Angular derivatives in a moving orthonormal frame

The top-order commutator acts once on each tensor slot. Testing on
solutions of the variational equation cancels those terms exactly.
The full time of a block is used only for homogeneous propagation.
-/

@[expose] public section
noncomputable section
open Set Real

namespace Vacuum.Angular
open Damping

/-- Determine one block length for all orders simultaneously. Here β
is the dimensional growth rate, including the factor ε². -/
theorem choose_length {C δ β : ℝ} {n : ℕ} (hC : 1 ≤ C)
    (hβ : 0 ≤ β) (hδ : n * β < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ j : ℕ, j ≤ n →
      exp (-δ * T) * (2*C * exp (β*T))^j < 1/4 := by
  obtain ⟨T,hT⟩ := exists_gt (max 0 (log (4*(2*C)^n)/(δ-n*β)))
  obtain ⟨hT,h⟩ := max_lt_iff.mp hT
  have h0 : 0 < C := by linarith
  have he : 1 ≤ exp (β*T) := one_le_exp_iff.mpr (mul_nonneg hβ hT.le)
  have hb : 1 ≤ 2*C * exp (β*T) := one_le_mul_of_one_le_of_one_le (by linarith) he
  rw [div_lt_iff₀ (sub_pos.mpr hδ), log_lt_iff_lt_exp (by positivity)] at h
  refine ⟨T,hT, fun j hj => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hj) (exp_pos _).le) ?_⟩
  rw [mul_pow, ← exp_natCast_mul, mul_left_comm, ← exp_add,
    show -δ * T + n * (β * T) = -(T*(δ-n*β)) by ring, exp_neg, ← div_eq_mul_inv]
  exact (div_lt_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ) < 4)).mpr (by linarith)

theorem damping_length {C ε β : ℝ} (hC : 1 ≤ C)
    (he : 0 < ε) (hβ : 0 ≤ β) (hgap : 100*β < 1/100) :
    ∃ T : ℝ, 0 < T ∧ ∀ j : ℕ, j ≤ 100 →
      exp (-(ε^2/8) * T) * (2*C * exp (β*ε^2*T))^j < 1/4 := by
  apply choose_length hC (by positivity)
  norm_num
  nlinarith [mul_lt_mul_of_pos_right hgap (sq_pos_of_pos he)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

abbrev Tensor (j : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℂ

variable {P : ℝ → Tensor j E} {a b t δ M : ℝ}

theorem slots {A : E →L[ℝ] E} {c : ℂ} {Q F : Tensor j E} {V : Fin j → ℝ → E}
    (hp : HasDerivAt P Q t)
    (hQ : ∀ z, Q z = c * P t z + F z -
      ∑ i, P t (Function.update z i (A (z i))))
    (hv : ∀ i, HasDerivAt (V i) (A (V i t)) t) :
    HasDerivAt (fun x => P x (V · x)) (c * P t (V · t) + F (V · t)) t := by
  have h := hp.hasFDerivAt.continuousMultilinearMap_apply
    (fun i => (hv i).hasFDerivAt)
  convert h.hasDerivAt using 1
  simp [hQ]

/-- Equation for a spatial jet in a parallel frame. The lower-order
terms are collected in F. The operator A is the derivative of the velocity. -/
def Equation (P : ℝ → Tensor j E) (A : ℝ → E →L[ℝ] E)
    (a b δ M : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∃ (c : ℂ) (Q F : Tensor j E), c.re ≤ -δ ∧ ‖F‖ ≤ M ∧
    HasDerivAt P Q t ∧
    ∀ z, Q z = c * P t z + F z - ∑ i, P t (Function.update z i (A t (z i)))

/-- The backward evolution of a final vector is bounded by D throughout
the block and by d at its initial point. They need not have the same size. -/
def Propagator (A : ℝ → E →L[ℝ] E) (a b d D : ℝ) : Prop :=
  ∀ z : E, ∃ V : ℝ → E, V b = z ∧ ‖V a‖ ≤ d * ‖z‖ ∧
    ∀ t ∈ Icc a b, HasDerivAt V (A t (V t)) t ∧ ‖V t‖ ≤ D * ‖z‖

theorem test_bound {Q : Tensor j E} {D : ℝ} {y z : Fin j → E}
    (hv : ∀ i, ‖y i‖ ≤ D * ‖z i‖) : ‖Q y‖ ≤ ‖Q‖ * D^j * ∏ i, ‖z i‖ := by
  apply (Q.le_opNorm y).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h' : (∏ i, ‖y i‖) ≤ (∏ i, D * ‖z i‖) := by
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i)
  simpa [Finset.prod_mul_distrib] using h'

variable {A : ℝ → E →L[ℝ] E} {d D : ℝ}

/-- The estimate has no exponential factor involving the norm of the
velocity gradient multiplied by the derivative order. -/
theorem block (hab : a ≤ b) (hδ : 0 < δ) (hM : 0 ≤ M) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hp : Equation P A a b δ M) (hv : Propagator A a b d D) :
    ‖P b‖ ≤ exp (-δ*(b-a)) * d^j * ‖P a‖ + M*D^j/δ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro z
  choose V hVb hVa hV using fun i => hv (z i)
  let N := ∏ i, ‖z i‖
  have hn : 0 ≤ N := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  let Y := fun t => P t (V · t)
  have rows : ∀ t ∈ Icc a b, ∃ c w : ℂ,
      HasDerivAt Y (c * Y t + w) t ∧ c.re ≤ -δ ∧ ‖w‖ ≤ M * D^j * N := by
    intro t ht
    obtain ⟨c,Q,F,hc,hF,hQ,eq⟩ := hp t ht
    refine ⟨c, F (V · t), slots hQ eq (fun i => (hV i t ht).1), hc, ?_⟩
    refine (test_bound (z := z) (fun i => (hV i t ht).2)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (by positivity)) hn

  have tr : Transport Y a b (-δ) (M * D^j * N) := by
    refine ⟨?_, fun t ht => rows t (Ico_subset_Icc_self ht)⟩
    intro t ht
    obtain ⟨_,_,h,_,_⟩ := rows t ht
    exact h.continuousAt.continuousWithinAt
  have eb : Y b = P b z := congrArg (P b) (funext hVb)
  rw [← eb]
  apply (tr.decay hab hδ).trans
  have ha : ‖Y a‖ ≤ ‖P a‖ * d^j * N := test_bound (fun i => hVa i)
  have h₁ := mul_le_mul_of_nonneg_right ha (exp_pos (-δ * (b-a))).le
  have h₂ : 0 ≤ M * D^j * N / δ * exp (-δ * (b-a)) := by positivity
  change _ ≤ _ * N
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁,h₂]

/-- The bound for an arbitrary number of full late blocks and a
single shorter initial block. In particular, the constant is independent
of how far back the starting face lies. -/
theorem iterate {T : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hT : 0 < T)
    (hc : exp (-δ*T) * d^j ≤ 1/4)
    (hp : Equation P A a b δ M)
    (hv : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → y-x ≤ T →
      Propagator A x y (if y-x = T then d else D) D) :
    ‖P b‖ ≤ D^j * ‖P a‖ + 2 * (M*D^j/δ) := by
  let B := D^j * ‖P a‖ + 2 * (M*D^j/δ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hf : 0 ≤ M*D^j/δ := by positivity
  have hq : 0 ≤ D^j * ‖P a‖ := by positivity
  have aux (n : ℕ) (y : ℝ) (hy : y ∈ Icc a b) (hny : y-a < n*T) : ‖P y‖ ≤ B := by
    induction n generalizing y with
    | zero => simp at hny; linarith [hy.1]
    | succ n ih =>
      have subt (x : ℝ) (hx : a ≤ x) : Equation P A x y δ M :=
        fun t ht => hp t ⟨hx.trans ht.1, ht.2.trans hy.2⟩
      by_cases hy' : y-a < T
      · have h := hv a y le_rfl hy.1 hy.2 hy'.le
        rw [ite_eq_right hy'.ne] at h
        apply (block hy.1 hδ hM hD hD (subt a le_rfl) h).trans
        have h₁ : exp (-δ * (y-a)) ≤ 1 :=
          exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hy.1))
        unfold B
        linarith [mul_le_mul_of_nonneg_right h₁ hq]

      · have hx : a ≤ y-T := by linarith
        have hyx : y-T ≤ y := by linarith
        have hu : y - (y-T) = T := by ring
        have h := hv (y-T) y hx hyx hy.2 hu.le
        rw [ite_eq_left hu] at h
        apply (block hyx hδ hM hd hD (subt _ hx) h).trans
        rw [hu]
        push_cast at hny
        have hi := ih (y-T) ⟨hx, hyx.trans hy.2⟩ (by linarith)
        have h₁ := mul_le_mul hc hi (norm_nonneg _) (by norm_num)
        unfold B at *
        linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/T)
  exact aux n b (right_mem_Icc.mpr hab) ((div_lt_iff₀ hT).mp hn)

end Vacuum.Angular
