module

public import Vacuum.Repair.Mixed

/-!
# Bounds on increments and highest derivatives

At derivative order zero only the first two estimates are active. At
each positive order, the same multiplier controls the top derivative.
The auxiliary relation records the inductive bound at the current
iterate, and will be discharged by induction from the zero correction.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

structure Stage (m : ℕ) (d : ℝ) where
  α : ℝ
  a : ℝ
  r : ℕ
  E : ℝ
  incoming : ℕ → ℝ
  budget : ℕ → ℝ → Prop
  core : 0 < a
  weight : 0 ≤ d
  size : 0 ≤ E
  small : E ≤ 1
  nonneg : ∀ n, 0 ≤ incoming n
  valid : ∀ n z, budget n z → 0 ≤ z

variable {m : ℕ} {d : ℝ}

structure Variation (S : Stage m d) (b C A : ℝ) (F : Family) : Prop where
  pos : 0 ≤ A
  base : ∀ n, Weighted m S.α b S.a C (F n)
  delta : ∀ n, Weighted m S.α (d+b) S.a (A*S.incoming n) (F (n+1) - F n)
  lower : 0 < S.r → Lower m S.α S.a d b S.r F
  top : ∀ w : Word, 0 < w.length → w.length = S.r → ∃ B : ℝ,
    ∀ n z, S.budget n z → Weighted m S.α (d+b) S.a (B+A*z) (prolong w F n)

namespace Variation

variable {S : Stage m d} {b c C A D B : ℝ} {F G : Family}

lemma nonneg (hf : Variation S b C A F) : 0 ≤ C := (hf.base 0).nonneg

lemma mono (hf : Variation S b C A F) (hC : C ≤ D) (hA : A ≤ B) :
    Variation S b D B F := by
  refine ⟨hf.pos.trans hA,fun n => (hf.base n).mono S.core hC,
    fun n => (hf.delta n).mono S.core (mul_le_mul_of_nonneg_right hA (S.nonneg n)),
    hf.lower,?_⟩
  intro w hw he
  obtain ⟨L,hL⟩ := hf.top w hw he
  exact ⟨L,fun n z hz => (hL n z hz).mono S.core
    (add_le_add_right (mul_le_mul_of_nonneg_right hA (S.valid n z hz)) _)⟩

lemma zero (S : Stage m d) (b : ℝ) : Variation S b 0 0 0 := by
  refine ⟨le_rfl,fun n => Weighted.zero _ _ _ _,?_,?_,?_⟩
  · intro n
    simp only [Pi.zero_apply, sub_zero, zero_mul]
    exact Weighted.zero _ _ _ _
  · intro hr
    refine ⟨fun _ => contDiff_const,Uniform.zero _ _ _ _,?_⟩
    intro w _ _
    exact ⟨0, fun n => by simp [prolong]; exact Weighted.zero _ _ _ _⟩
  intro w _ _
  refine ⟨0,fun n z _ => ?_⟩
  simp [prolong]
  exact Weighted.zero _ _ _ _

lemma constant (S : Stage m d) (v : ℝ) : Variation S 0 |v| 0 (fun _ _ => v) := by
  have hv := Weighted.const m S.α S.a v S.core
  refine ⟨le_rfl,fun _ => hv,?_,?_,?_⟩
  · intro n
    rw [sub_self, zero_mul]
    exact Weighted.zero _ _ _ _
  · intro hr
    refine ⟨fun _ => contDiff_const,⟨|v|,fun _ => hv⟩,?_⟩
    intro w hw _
    refine ⟨0,fun n => ?_⟩
    rw [prolong, jet_const v w (List.ne_nil_of_length_pos hw)]
    exact Weighted.zero _ _ _ _
  intro w hw _
  refine ⟨0,fun n z _ => ?_⟩
  rw [prolong, jet_const v w (List.ne_nil_of_length_pos hw), zero_mul, add_zero, add_zero]
  exact Weighted.zero _ _ _ _

lemma add (hf : Variation S b C A F) (hg : Variation S b D B G) :
    Variation S b (C+D) (A+B) (F+G) := by
  refine ⟨add_nonneg hf.pos hg.pos,fun n => (hf.base n).add (hg.base n),?_,?_,?_⟩
  · intro n
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
    exact (hf.delta n).add (hg.delta n)
  · intro hr
    have H := hf.lower hr
    have J := hg.lower hr
    refine ⟨H.smooth.add J.smooth,H.base.add J.base,?_⟩
    intro w hw he
    rw [prolong_add H.smooth J.smooth]
    exact (H.lower w hw he).add (J.lower w hw he)
  intro w hw he
  obtain ⟨L,hL⟩ := hf.top w hw he
  obtain ⟨M,hM⟩ := hg.top w hw he
  have hr : 0 < S.r := he ▸ hw
  refine ⟨L+M,fun n z hz => ?_⟩
  rw [prolong_add (hf.lower hr).smooth (hg.lower hr).smooth, add_mul, add_add_add_comm]
  exact (hL n z hz).add (hM n z hz)

lemma neg (hf : Variation S b C A F) : Variation S b C A (-F) := by
  refine ⟨hf.pos,fun n => (hf.base n).neg,?_,?_,?_⟩
  · intro n
    simp only [Pi.neg_apply, ← neg_sub']
    exact (hf.delta n).neg
  · intro hr
    have H := hf.lower hr
    refine ⟨H.smooth.neg,H.base.neg,?_⟩
    intro w hw he
    rw [prolong_neg]
    exact (H.lower w hw he).neg
  intro w hw he
  obtain ⟨L,hL⟩ := hf.top w hw he
  rw [prolong_neg]
  exact ⟨L,fun n z hz => (hL n z hz).neg⟩

lemma sub (hf : Variation S b C A F) (hg : Variation S b D B G) :
    Variation S b (C+D) (A+B) (F-G) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma smul (hf : Variation S b C A F) (v : ℝ) :
    Variation S b (|v| * C) (|v| * A) (v • F) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.pos,fun n => (hf.base n).smul v,?_,?_,?_⟩
  · intro n
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, mul_assoc]
    exact (hf.delta n).smul v
  · intro hr
    have H := hf.lower hr
    refine ⟨H.smooth.smul v,H.base.smul v,?_⟩
    intro w hw he
    rw [prolong_smul H.smooth]
    exact (H.lower w hw he).smul v
  intro w hw he
  obtain ⟨L,hL⟩ := hf.top w hw he
  have hr : 0 < S.r := he ▸ hw
  refine ⟨|v| * L,fun n z hz => ?_⟩
  rw [prolong_smul (hf.lower hr).smooth, mul_assoc |v| A, ← mul_add]
  exact (hL n z hz).smul v

end Variation
end Vacuum.Repair
