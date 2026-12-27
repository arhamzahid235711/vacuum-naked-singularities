module

public import Vacuum.Repair.Differentiation

/-!
# Weighted Cartesian Hölder arithmetic
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair.Weighted

variable {f g : Scalar} {m n : ℕ} {a α b c K L : ℝ}

lemma mono (ha : 0 < a) (hf : Weighted m α b a K f) (hle : K ≤ L) :
    Weighted m α b a L f := by
  refine ⟨hf.nonneg.trans hle,hf.regular,?_,?_⟩
  · intro w hw x
    exact (hf.bound w hw x).trans (mul_le_mul_of_nonneg_right hle
      (Real.rpow_nonneg (radius_pos ha _).le _))
  intro w hw x y hxy
  exact (hf.holder w hw x y hxy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (by positivity)) (Real.rpow_nonneg (radius_pos ha _).le _))

lemma lower (hf : Weighted m α b a K f) (hn : n ≤ m) : Weighted n α b a K f :=
  ⟨hf.nonneg,hf.regular.of_le (by exact_mod_cast hn),
    fun w hw => hf.bound w (hw.trans hn),fun w hw => hf.holder w (hw.trans hn)⟩

lemma value (hf : Weighted m α b a K f) (x : Space) : |f x| ≤ K * radius a x ^ (-b) := by
  simpa using hf.bound [] (by simp) x

lemma jump (hf : Weighted m α b a K f) (x y : Space) (hxy : ‖x-y‖ ≤ radius a x/8) :
    |f x - f y| ≤ K * ‖x-y‖^α * radius a x ^ (-(b+α)) := by
  simpa using hf.holder [] (by simp) x y hxy

lemma at_zero (hK : 0 ≤ K) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ K * radius a x ^ (-b))
    (hh : ∀ x y, ‖x-y‖ ≤ radius a x/8 →
      |f x - f y| ≤ K * ‖x-y‖^α * radius a x ^ (-(b+α))) :
    Weighted 0 α b a K f := by
  refine ⟨hK, by simpa using hf, ?_, ?_⟩ <;> intro w hw <;>
    have he : w = [] := by simpa using hw
  · simpa [he] using hb
  · simpa [he] using hh

lemma derivative (hf : Weighted (m+1) α b a K f) (i : Index) :
    Weighted m α (b+1) a K (diff i f) := by
  refine ⟨hf.nonneg,diff_regular hf.regular i le_rfl,?_,?_⟩ <;> intro w hw
  · have h := hf.bound (w++[i]) (by simpa)
    simpa [jet_append, add_assoc, add_comm, add_left_comm] using h
  have h := hf.holder (w++[i]) (by simpa)
  simpa [jet_append, add_assoc, add_comm, add_left_comm] using h

lemma succ (hf : Weighted 0 α b a K f) (hd : Differentiable ℝ f)
    (hi : ∀ i, Weighted m α (b+1) a K (diff i f)) : Weighted (m+1) α b a K f := by
  refine ⟨hf.nonneg,contDiff_succ_of_diff hd (fun i => (hi i).regular),?_,?_⟩
  · intro w hw
    cases w using List.reverseRecOn with
    | nil => exact hf.bound [] le_rfl
    | append_singleton v i =>
      have h := (hi i).bound v (by simpa using hw)
      simpa [jet_append, add_assoc, add_comm, add_left_comm] using h
  intro w hw
  cases w using List.reverseRecOn with
  | nil => exact hf.holder [] le_rfl
  | append_singleton v i =>
    have h := (hi i).holder v (by simpa using hw)
    simpa [jet_append, add_assoc, add_comm, add_left_comm] using h

lemma zero (m : ℕ) (α b a : ℝ) : Weighted m α b a 0 0 := by
  refine ⟨le_rfl,contDiff_const,?_,?_⟩ <;> simp

lemma const (m : ℕ) (α a c : ℝ) (ha : 0 < a) : Weighted m α 0 a |c| (fun _ => c) := by
  refine ⟨abs_nonneg _,contDiff_const,?_,?_⟩
  · intro w hw x
    by_cases he : w = []
    · simp [he]
    rw [jet_const _ _ he, Pi.zero_apply, abs_zero]
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (radius_pos ha x).le _)
  intro w hw x y hxy
  have h : jet w (fun _ => c) x = jet w (fun _ => c) y := by
    by_cases he : w = []
    · simp [he]
    rw [jet_const _ _ he]
    rfl
  rw [h, sub_self, abs_zero]
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (radius_pos ha x).le _)

lemma add (hf : Weighted m α b a K f) (hg : Weighted m α b a L g) :
    Weighted m α b a (K+L) (f+g) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,hf.regular.add hg.regular,?_,?_⟩
  · intro w hw x
    rw [jet_add hf.regular hg.regular w hw, Pi.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf.bound w hw x) (hg.bound w hw x))
  intro w hw x y hxy
  rw [jet_add hf.regular hg.regular w hw, Pi.add_apply, Pi.add_apply,
    add_sub_add_comm, add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.holder w hw x y hxy) (hg.holder w hw x y hxy))

lemma neg (hf : Weighted m α b a K f) : Weighted m α b a K (-f) := by
  refine ⟨hf.nonneg,hf.regular.neg,?_,?_⟩
  · intro w hw x
    simpa using hf.bound w hw x
  intro w hw x y hxy
  rw [jet_neg, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  exact hf.holder w hw x y hxy

lemma sub (hf : Weighted m α b a K f) (hg : Weighted m α b a L g) :
    Weighted m α b a (K+L) (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma smul (hf : Weighted m α b a K f) (z : ℝ) :
    Weighted m α b a (|z| * K) (z • f) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.nonneg,contDiff_const.smul hf.regular,?_,?_⟩
  · intro w hw x
    rw [jet_smul hf.regular z w hw, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.bound _ hw _) (abs_nonneg z)
  intro w hw x y hxy
  rw [jet_smul hf.regular z w hw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_sub, abs_mul, mul_assoc |z|, mul_assoc |z|]
  exact mul_le_mul_of_nonneg_left (hf.holder _ hw _ _ hxy) (abs_nonneg z)

lemma sum {ι : Type*} (s : Finset ι) (F : ι → Scalar) (C : ι → ℝ)
    (hf : ∀ i ∈ s, Weighted m α b a (C i) (F i)) :
    Weighted m α b a (∑ i ∈ s, C i) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero m α b a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end Vacuum.Repair.Weighted
