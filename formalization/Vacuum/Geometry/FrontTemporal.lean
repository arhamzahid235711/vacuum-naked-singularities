module

public import Vacuum.Geometry.FrontDyadicEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mixed time recovery without a spare order on the source. An
angular derivative of the old unknown always comes with a small
drift. The only unsuppressed lower term has strictly lower order. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology

variable {n k p : ℕ} {x : Vec} {β : ℝ} {E : Tetrad} {F B : Scalar}

theorem break_time (hk : k < n) (hx : x 0 = 0) (hf : ContDiffAt ℝ n F x) :
    sumSq (k+1) F x ≤ cutSq n F x + (bundle (k+1)).card * sumSq k (du 1 F) x := by
  have h (I : List Slot) (hi : I ∈ bundle (k+1)) :
      normSq (iter I F x) ≤
      (if 0 ∉ I ∧ 1 ∉ I then normSq (iter I F x) else 0) + sumSq k (du 1 F) x := by
    have hl := (mem_bundle ..).mp hi
    split
    · exact le_add_of_nonneg_right (sumSq_nonneg ..)
    next he =>
      rw [zero_add]
      by_cases hm : 0 ∈ I
      · obtain ⟨w,_,hw,_⟩ := iter_outer hf (hl.trans hk) hm
        rw [hw,du,conormal,ite_eq_left rfl,hx,zero_smul,D,map_zero,normSq_zero]
        exact sumSq_nonneg ..
      obtain ⟨w,hw,_,hw'⟩ := iter_outer (hf.of_le (Nat.cast_le.mpr hk)) hl
        (show (1:Slot) ∈ I from by by_contra hn; exact he ⟨hm,hn⟩)
      rw [hw']
      exact sumSq_ge (by omega) _ _
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_filter]
  apply add_le_add_left
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => normSq_nonneg _)
  intro I hI
  obtain ⟨hl,ht⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨(mem_bundle ..).mpr (((mem_bundle ..).mp hl).trans hk),ht⟩

theorem advect_rate (hk : k < n) (i : Slot) (hb : ContDiffAt ℝ n B x)
    (hf : ContDiffAt ℝ n F x) :
    sumSq k (advect i B F) x ≤ productConstant k * bracketRate n (B,F) x := by
  apply sumSq_product (hb.of_le (Nat.cast_le.mpr hk.le)) (du_reg (hf.of_le (Nat.cast_le.mpr hk)) i)
  intro I J h
  have he : iter J (du i F) = iter (J ++ [i]) F := by rw [iter_append]; rfl
  rw [he]
  have ht : I.length + (J ++ [i]).length ≤ n := by simp; omega
  unfold bracketRate
  rcases low_split (ht.trans (Nat.le_succ _)) with ha|ha
  · exact (mul_le_mul (sumSq_ge ha _ _) (sumSq_ge (I:=J++[i]) (by omega) _ _)
      (normSq_nonneg _) (sumSq_nonneg ..)).trans
      (le_add_of_nonneg_left (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)))
  · exact (mul_le_mul (sumSq_ge (I:=I) (by omega) _ _) (sumSq_ge ha _ _)
      (normSq_nonneg _) (sumSq_nonneg ..)).trans
      (le_add_of_nonneg_right (mul_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..)))

theorem full_nonneg (n p : ℕ) (hb : 0 ≤ β) (E : Tetrad) (F : Scalar) (x : Vec) :
    0 ≤ fullRate n p β E F x :=
  add_nonneg (add_nonneg (add_nonneg (sumSq_nonneg ..) (bracket_nonneg ..))
    (bracket_nonneg ..)) (mul_nonneg hb (sumSq_nonneg ..))

theorem time_rate (p : ℕ) (hk : k < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β E F x, 0 ≤ β → x ∈ base →
      ContDiffAt ℝ n (E 1) x → ContDiffAt ℝ (↑(n+1:ℕ)) F x →
      sumSq k (du 1 F) x ≤ C * (fullRate n p β E F x + sumSq k F x) := by
  obtain ⟨D,hD,hd⟩ := (factor_coeff p).bounded k compact inside
  have hP := productConstant_nonneg k
  refine ⟨8+8*productConstant k+2*productConstant k*D,by positivity,?_⟩
  intro β E F x hb hx he hf
  have hh := inside hx
  have hr := reduced_reg p hh he hf
  have hf' := hf.of_le (Nat.cast_le.mpr (Nat.le_succ n))
  have ha (i : Slot) := (advect_reg i (shift_reg he i) hf).of_le (Nat.cast_le.mpr hk.le)
  have ht (i : Slot) := advect_rate hk i (shift_reg he i) hf'
  have hu := (factor_coeff p x hh).of_le (Nat.cast_le.mpr (le_refl k) |>.trans (by simp))
  have hv := hf'.of_le (Nat.cast_le.mpr hk.le)
  have hw := (sumSq_rough hu hv).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hd _ hx) (sumSq_nonneg ..)) hP)
  have h₀ := hr.of_le (Nat.cast_le.mpr hk.le)
  have h₁ := sumSq_sub h₀ (ha 3)
  have h₂ := sumSq_sub (h₀.sub (ha 3)) (ha 2)
  have h₃ := sumSq_sub ((h₀.sub (ha 3)).sub (ha 2)) (hu.mul hv)
  have hq : (fun y => reduced p E F y - advect 3 (shift E 3) F y -
      advect 2 (shift E 2) F y - factor p y * F y) = du 1 F := by
    funext y; unfold reduced free; ring
  rw [hq] at h₃
  let T := fullRate n p β E F x + sumSq k F x
  have hT : 0 ≤ T := add_nonneg (full_nonneg _ _ hb _ _ _) (sumSq_nonneg ..)
  have hF : sumSq k F x ≤ T := le_add_of_nonneg_left (full_nonneg _ _ hb _ _ _)
  have hB : bracketRate n (shift E 2,F) x + bracketRate n (shift E 3,F) x ≤ T := by
    unfold T fullRate
    linarith only [sumSq_nonneg n (reduced p E F) x,mul_nonneg hb (sumSq_nonneg n F x),
      sumSq_nonneg k F x]
  have hG : sumSq k (reduced p E F) x ≤ T := by
    apply (sumSq_mono hk.le _ _).trans
    unfold T fullRate
    linarith only [bracket_nonneg n (shift E 2,F) x,bracket_nonneg n (shift E 3,F) x,
      mul_nonneg hb (sumSq_nonneg n F x),sumSq_nonneg k F x]
  change _ ≤ _ * T
  linarith only [h₁,h₂,h₃,ht 2,ht 3,hw,hG,mul_le_mul_of_nonneg_left hF (mul_nonneg hP hD),
    mul_le_mul_of_nonneg_left hB hP,mul_nonneg hP (bracket_nonneg n (shift E 2,F) x)]

end Vacuum.Geometry.Spin.Spherical.Round.Front
