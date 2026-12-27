module

public import Vacuum.Fixed.Approximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transfer of the Schur bound to fields

The same argument treats products, gradient products and the intrinsic
correction in the curl. Only the formula for the moments of the modal
interaction and its order depend on the operator.
-/

@[expose] public section
noncomputable section
open Set Filter
namespace Vacuum.Fixed.Zonal

abbrev Interaction := ℕ → ℕ → ℝ → ℝ

structure Multiplier (W : Interaction) (M : Symbol) : Prop where
  cont : ∀ i j, ContinuousOn (W i j) heights
  moment_eq : ∀ i j l, moment (W i j) (2*l) = M i j l * gaunt i j l

theorem one_multiplier : Multiplier (fun i j t => base i t * base j t) oneSymbol :=
  ⟨factor_cont,fun i j l => by rw [oneSymbol,one_mul]; rfl⟩

theorem grad_multiplier : Multiplier grad coupling := ⟨grad_cont,grad_moment⟩
theorem curl_multiplier : Multiplier couplingTerm correction := ⟨coupling_cont,coupling_moment⟩

def expansion (W : Interaction) (m n : ℕ) (u v : Coeff) (s : Finset ℕ) (t : ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, (unweight m u i * unweight n v j)*W i j t

variable {W : Interaction} {M : Symbol} {m n k p q : ℕ} {C : ℝ}
  {f : ℝ → ℝ} {u v : Coeff}

theorem Multiplier.inner (h : Multiplier W M) (s : Finset ℕ) (i : ℕ) :
    ContinuousOn (fun t => ∑ j ∈ s, (unweight m u i * unweight n v j)*W i j t) heights :=
  continuousOn_finsetSum s (fun j _ => (h.cont i j).const_mul _)

theorem Multiplier.weighted_expansion (h : Multiplier W M) (s : Finset ℕ) (l : ℕ) :
    weighted k (expansion W (k+p) (k+q) u v s) l =
      output (kernel M p q k) s s u v l := by
  unfold weighted expansion output
  rw [moment_finite (h.inner s),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [moment_finite (fun j => (h.cont i j).const_mul _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [moment_scale,h.moment_eq,kernel,unweight_apply,unweight_apply]
  have hi := freq_pos i
  have hj := freq_pos j
  field_simp

theorem Multiplier.estimate (h : Multiplier W M) (ho : Order M p q C)
    (hk : 4 ≤ k) (hu : Approx (expansion W (k+p) (k+q) u v) f) (hi : Invariant f) :
    Estimate k f (productBound k C * (‖u‖*‖v‖)) := by
  have ha := mul_nonneg (productBound_nonneg k ho.nonneg)
    (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  apply Estimate.of_limit hu.value hi ha (Eventually.of_forall hu.cont) hu.limit
  apply Eventually.of_forall
  intro s L
  simp_rw [h.weighted_expansion]
  exact (ho.localized hk).output_bound _ _ _ _ _

end Vacuum.Fixed.Zonal
