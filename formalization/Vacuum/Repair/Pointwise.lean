module

public import Vacuum.Repair.LocalJets

/-!
# Spatial derivative bounds at one point and one radius
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

structure Pointwise (m : ℕ) (b R K : ℝ) (x : Space) (f : Scalar) : Prop where
  nonneg : 0 ≤ K
  regular : ContDiffAt ℝ m f x
  bound : ∀ w : Word, w.length ≤ m → |jet w f x| ≤ K * R ^ (-(b+(w.length:ℝ)))

namespace Pointwise

variable {m n : ℕ} {x : Space} {f g : Scalar} {b c R s K L : ℝ}

lemma mono (hR : 0 < R) (hf : Pointwise m b R K x f) (hl : K ≤ L) :
    Pointwise m b R L x f :=
  ⟨hf.nonneg.trans hl,hf.regular,fun w hw => (hf.bound w hw).trans
    (mul_le_mul_of_nonneg_right hl (by positivity))⟩

lemma lower (hf : Pointwise m b R K x f) (hn : n ≤ m) : Pointwise n b R K x f :=
  ⟨hf.nonneg, hf.regular.of_le (by exact_mod_cast hn),fun w hw => hf.bound w (hw.trans hn)⟩

lemma congr (hf : Pointwise m b R K x f) (h : g =ᶠ[𝓝 x] f) : Pointwise m b R K x g := by
  refine ⟨hf.nonneg,hf.regular.congr_of_eventuallyEq h,fun w hw => ?_⟩
  rw [(jet_local h w).eq_of_nhds]
  exact hf.bound w hw

lemma zero (m : ℕ) (b R : ℝ) (x : Space) : Pointwise m b R 0 x 0 :=
  ⟨le_rfl,contDiffAt_const,by simp⟩

lemma value (hf : Pointwise m b R K x f) : |f x| ≤ K * R ^ (-b) := by
  simpa using hf.bound [] (by simp)

lemma derivative (hf : Pointwise (m+1) b R K x f) (i : Index) :
    Pointwise m (b+1) R K x (diff i f) := by
  refine ⟨hf.nonneg,diff_regular_at hf.regular i le_rfl,fun w hw => ?_⟩
  have h := hf.bound (w++[i]) (by simpa)
  simpa [jet_append, add_assoc, add_comm, add_left_comm] using h

lemma const (m : ℕ) (hR : 0 < R) (x : Space) (c : ℝ) :
    Pointwise m 0 R |c| x (fun _ => c) := by
  refine ⟨abs_nonneg _,contDiffAt_const, fun w _ => ?_⟩
  by_cases he : w = []
  · simp [he]
  rw [jet_const c w he, Pi.zero_apply,abs_zero]
  positivity

lemma sub (hf : Pointwise m b R K x f) (hg : Pointwise m b R L x g) :
    Pointwise m b R (K+L) x (f-g) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, hf.regular.sub hg.regular,fun w hw => ?_⟩
  rw [sub_eq_add_neg,jet_add_at (g := -g) hf.regular hg.regular.neg w hw, jet_neg, Pi.neg_apply,
    ← sub_eq_add_neg,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.bound w hw) (hg.bound w hw))

theorem mul (hR : 0 < R) (hf : Pointwise m b R K x f) (hg : Pointwise m c R L x g) :
    Pointwise m (b+c) R (2^m*K*L) x (f*g) := by
  have hK := hf.nonneg
  have hL := hg.nonneg
  have hm {m : ℕ} {b c : ℝ} {f g : Scalar} (hf : Pointwise m b R K x f) (hg : Pointwise m c R L x g) : |f x * g x| ≤ K*L * R ^ (-(b+c)) := by
    rw [abs_mul, neg_add, Real.rpow_add hR, mul_mul_mul_comm]
    exact mul_le_mul hf.value hg.value (abs_nonneg _) (by positivity)
  induction m generalizing b c f g with
  | zero =>
    refine ⟨by positivity,hf.regular.mul hg.regular,fun w hw => ?_⟩
    have he : w = [] := by simpa using hw
    simpa [he] using hm hf hg
  | succ m ih =>
    refine ⟨by positivity,hf.regular.mul hg.regular,fun w hw => ?_⟩
    cases w using List.reverseRecOn with
    | nil =>
      simp only [jet_nil, Pi.mul_apply, List.length_nil,Nat.cast_zero,add_zero]
      apply (hm hf hg).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK
        (one_le_pow₀ (by norm_num))) hL
    | append_singleton w i =>
      have hw' : w.length ≤ m := by simpa using hw
      have h₁ := ih (hf.derivative i) (hg.lower (Nat.le_succ m))
      have h₂ := ih (hf.lower (Nat.le_succ m)) (hg.derivative i)
      rw [jet_mul_last_at hf.regular hg.regular w i hw']
      apply (abs_add_le _ _).trans
      apply (add_le_add (h₁.bound w hw') (h₂.bound w hw')).trans
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, pow_succ]
      exact le_of_eq (by ring_nf)

end Pointwise
end Vacuum.Repair
