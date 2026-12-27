module

public import Vacuum.Fixed.CompositionBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplication below the algebra threshold

Four extra orders on the second factor provide the entire
summable weight. The first factor need only have a convergent
classical expansion. In the application it is the composition
of a smooth test with the measured height.
-/

@[expose] public section
noncomputable section
open Set Filter
namespace Vacuum.Fixed.Zonal.Change

theorem low_localized (m : ℕ) : Localized (kernel oneSymbol 0 4 m) (kernelScale 1 m) := by
  have hs : 0 ≤ kernelScale 1 m := by unfold kernelScale; positivity
  refine ⟨hs,kernel_support _ _ _ _,?_⟩
  intro i j l
  by_cases he : kernel oneSymbol 0 4 m i j l = 0
  · rw [he,abs_zero]
    exact mul_nonneg hs (decay_pos _).le
  have ht := kernel_support _ _ _ _ _ _ _ he
  have hk : kernel oneSymbol 0 4 m i j l = kernel oneSymbol 0 0 m i j l / freq j^4 := by
    unfold kernel
    rw [Nat.add_zero,pow_add,div_div,mul_assoc (freq i ^ m)]
  rw [hk,abs_div,abs_of_pos (pow_pos (freq_pos j) 4)]
  apply (div_le_div_of_nonneg_right (order_one.raw m ht) (pow_pos (freq_pos j) 4).le).trans
  let a := min i j
  have ha := freq_pos a
  have hj := freq_pos j
  rw [div_div,decay,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs
  calc
    _ ≤ freq a * freq a^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_le_freq a) _) ha.le
    _ = freq a^4 := by ring
    _ ≤ freq j^4 := pow_le_pow_left₀ ha.le (freq_mono (min_le_right _ _)) _
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_freq _))

variable {m n : ℕ} {u v : Coeff} {f g : ℝ → ℝ} {a b : ℝ}

theorem mixed_approx (h : Approx (partialSeries m 0 u) f)
    (j : Approx (partialSeries n 0 v) g) :
    Approx (expansion (fun i j t => base i t*base j t) m n u v) (fun t => f t*g t) := by
  apply (h.mul j).congr
  intro s t _
  dsimp only [partialSeries,expansion,term,dmode_zero,base]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mixed_product (h : Estimate m f a) (hs : InOrder 3 f) (j : Estimate (m+4) g b) :
    Estimate m (fun t => f t*g t) (productBound m 1*(a*b)) := by
  obtain ⟨u,hu,ha⟩ := h.coeff
  obtain ⟨v,hv,hb⟩ := j.coeff
  obtain ⟨_,ht⟩ := hs
  have hi : Invariant (fun t => f t*g t) := by
    intro t hw
    simp only [h.invariant t hw,j.invariant t hw]
  have hp : Approx (partialSeries m 0 u) f :=
    (mode_approx le_rfl ht).congr (fun s _ _ => congrFun (mode_series hu s) _)
  have hr := mixed_approx hp (hv.approx (by omega) j.cont j.invariant)
  have hn := productBound_nonneg m zero_le_one
  have hx : Estimate m (fun t => f t*g t) (productBound m 1*(‖u‖*‖v‖)) := by
    apply Estimate.of_limit hr.value hi
      (mul_nonneg hn (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (Eventually.of_forall hr.cont) hr.limit
    apply Eventually.of_forall
    intro s L
    have he (l : ℕ) := one_multiplier.weighted_expansion (k := m) (p := 0) (q := 4)
      (u := u) (v := v) s l
    simp only [Nat.add_zero] at he
    simp_rw [he]
    exact (low_localized m).output_bound _ _ _ _ _
  exact hx.mono (mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) h.nonneg) hn)

theorem scalar_product (h : Estimate m f a) (hs : InOrder 3 f) (j : Estimate n g b)
    (hn : 7 ≤ n) (hm : m ≤ n) :
    Estimate m (fun t => f t*g t) (productBound m 1*(a*b)) := by
  by_cases hu : 4 ≤ m
  · exact h.mul (j.lower_order hm) hu
  exact mixed_product h hs (j.lower_order (by omega))

end Vacuum.Fixed.Zonal.Change
