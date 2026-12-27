module

public import Vacuum.Geometry.FrontTemporal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recovery through the same top order on every shell. The number
of shells, starting scale, and terminal clock are absent from all
constants. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology

variable {n k N p m : ℕ} {x : Vec} {β : ℝ} {E : Tetrad} {F : Scalar}

theorem base_zero (hx : x ∈ base) : x 0 = 0 := by
  obtain ⟨w,_,rfl⟩ := hx
  rw [atRatio_front]; rfl

theorem mixed_rate (p : ℕ) (hk : k ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β E F x, 0 ≤ β → x ∈ base →
      ContDiffAt ℝ n (E 1) x → ContDiffAt ℝ (↑(n+1:ℕ)) F x →
      sumSq k F x ≤ C * (cutSq n F x + fullRate n p β E F x) := by
  induction k with
  | zero =>
    refine ⟨1,zero_le_one,fun β E F x hb _ _ _ => ?_⟩
    rw [one_mul]
    apply le_add_of_le_of_nonneg _ (full_nonneg _ _ hb _ _ _)
    simp only [sumSq,bundle,Finset.sum_singleton]
    exact Finset.single_le_sum (f:=fun w => normSq (iter w F x)) (fun _ _ => normSq_nonneg _)
      (show [] ∈ cutWords n by simp [cutWords,mem_bundle])
  | succ k ih =>
    obtain ⟨C,hC,hc⟩ := ih (by omega)
    obtain ⟨D,hD,hd⟩ := time_rate p (show k < n by omega)
    refine ⟨1 + (bundle (k+1)).card * (D*(1+C)),by positivity,?_⟩
    intro β E F x hb hx he hf
    have ht := break_time hk (base_zero hx) (hf.of_le (Nat.cast_le.mpr (Nat.le_succ n)))
    apply ht.trans
    rw [add_mul,one_mul,mul_assoc (↑(bundle (k+1)).card : ℝ),mul_assoc D,add_mul,one_mul]
    refine add_le_add (le_add_of_nonneg_right (full_nonneg _ _ hb _ _ _)) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (hd _ _ _ _ hb hx he hf).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_add_of_nonneg_left (cutSq_nonneg ..)) (hc _ _ _ _ hb hx he hf)) hD)

theorem integrated_cut {A : ℝ} (hf : FrontSmooth n F)
    (h : ∀ v ∈ doubled, slice 0 v (cutSq n F) ≤ A) : cutMass 0 (cutSq n F) ≤ A := by
  have hi : IntegrableOn (fun _ : ℝ => A) doubled volume :=
    continuous_const.integrableOn_Icc
  rw [hf.cuts.mass]
  apply (setIntegral_mono_on hf.cuts.rows hi measurableSet_Icc h).trans_eq
  norm_num [doubled,Real.volume_real_Icc]

theorem Step.recover {A D C : ℝ} (h : Step n p β A E F) (hb : 0 ≤ β)
    (hv : ∀ v ∈ doubled, slice 0 v (cutSq n F) ≤ D)
    (hC : 0 ≤ C)
    (hc : ∀ β E F x, 0 ≤ β → x ∈ base → ContDiffAt ℝ n (E 1) x →
      ContDiffAt ℝ (↑(n+1:ℕ)) F x →
      sumSq n F x ≤ C * (cutSq n F x + fullRate n p β E F x)) :
    cutMass 0 (sumSq n F) ≤ C*(D + A) := by
  have hf : FrontSmooth n F := fun _ ht y _ =>
    (h.smooth _ ht y).of_le (Nat.cast_le.mpr (Nat.le_succ n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (integrated_cut hf hv) h.source) hC)
  unfold cutMass
  have he := integral_add hf.cuts.finite h.cont.finite
  simp only [Function.comp_apply] at he
  rw [← he,← integral_const_mul]
  apply setIntegral_mono_on hf.finite.finite ((hf.cuts.finite.add h.cont.finite).const_mul C)
    labels_compact.measurableSet
  intro w hw
  simp only [Function.comp_apply,Pi.add_apply,atRatio_front]
  exact hc _ _ _ _ hb (valid hw.1 _ hw.2) (h.high _ hw.1 _ hw.2) (h.smooth _ hw.1 _)

theorem dyadic_recovery (n p m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N β A E L F G, Steps n p m N β A E L F G →
      ∀ i ≤ N, (∀ v ∈ doubled, slice 0 v (cutSq n (F i)) ≤ C * A) ∧
        cutMass 0 (sumSq n (F i)) ≤ C * A := by
  obtain ⟨D,hD,hd⟩ := dyadic_angular n p m
  obtain ⟨C,hC,hc⟩ := mixed_rate p (le_refl n)
  refine ⟨D+C*(D+1),by positivity,?_⟩
  intro N β A E L F G h i hi
  have hg := hd N β A E L F G h i hi
  have ha := h.size
  rw [add_mul]
  refine ⟨fun v hv => (hg _ hv).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [mul_assoc C,add_mul,one_mul]
  exact ((h.left i hi).recover h.small hg hC hc).trans
    (le_add_of_nonneg_left (mul_nonneg hD ha))

end Vacuum.Geometry.Spin.Spherical.Round.Front
