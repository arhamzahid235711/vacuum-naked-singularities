module

public import Vacuum.Repair.Response

/-!
# Polynomial size and differential order in the metric perturbation

The two degrees track powers of the amplitude E in the value and in
the variation respectively. The extracted constants depend only on the
displayed expressions, m and d, independently of every Stage parameter.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {d : ℝ}

structure Sample (S : Stage m d) (P : ℕ → Data) : Prop where
  met : ∀ i j, Variation S 0 S.E 1 (fun n => ((P n)-Data.flat).met i j)
  curv : ∀ i j, Variation S 1 S.E 1 (fun n => (P n).curv i j)
  dg : ∀ p i j, Variation S 1 S.E 1 (fun n => (P n).dg p i j)
  ddg : ∀ p q i j, Variation S 2 S.E 1 (fun n => (P n).ddg p q i j)
  dk : ∀ p i j, Variation S 2 S.E 1 (fun n => (P n).dk p i j)

def Degree (m : ℕ) (d b : ℝ) (p q : ℕ) (F : Data → Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Stage m d) (P : ℕ → Data), Sample S P →
    Variation S b (C*S.E^p) (C*S.E^q) (fun n => F (P n))

namespace Degree

variable {b c : ℝ} {p q p' q' u v : ℕ} {F G : Data → Scalar}

lemma grade (hf : Degree m d b p q F) (hp : u ≤ p) (hq : v ≤ q) :
    Degree m d b u v F := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,fun S P hP => (h S P hP).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one S.size S.small hp) hC)
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one S.size S.small hq) hC)⟩

lemma primitive (h : ∀ (S : Stage m d) (P : ℕ → Data), Sample S P →
    Variation S b S.E 1 (fun n => F (P n))) : Degree m d b 1 0 F := by
  refine ⟨1,one_pos.le,fun S P hP => ?_⟩
  simpa using h S P hP

lemma constant (m : ℕ) (d v : ℝ) : Degree m d 0 0 0 (fun _ _ => v) := by
  refine ⟨|v|, abs_nonneg _,fun S _ _ => ?_⟩
  simp only [pow_zero, mul_one]
  exact (Variation.constant S v).mono le_rfl (abs_nonneg v)

lemma add (hf : Degree m d b p q F) (hg : Degree m d b p q G) :
    Degree m d b p q (fun D => F D + G D) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨A,hA,k⟩ := hg
  refine ⟨C+A, by positivity,fun S P hP => ?_⟩
  rw [add_mul, add_mul]
  exact (h S P hP).add (k S P hP)

lemma neg (hf : Degree m d b p q F) : Degree m d b p q (fun D => -F D) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,fun S P hP => (h S P hP).neg⟩

lemma sub (hf : Degree m d b p q F) (hg : Degree m d b p q G) :
    Degree m d b p q (fun D => F D - G D) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma smul (hf : Degree m d b p q F) (z : ℝ) :
    Degree m d b p q (fun D => z • F D) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨|z| * C,by positivity,fun S P hP => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact (h S P hP).smul z

lemma sum (F : Index → Data → Scalar) (h : ∀ i, Degree m d b p q (F i)) :
    Degree m d b p q (fun D x => ∑ i, F i D x) := by
  choose C hC hF using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i,fun S P hP => ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Variation.sum Finset.univ (fun i n => F i (P n)) _ _ (fun i _ => hF i S P hP)

lemma mul (hf : Degree m d b p q F) (hg : Degree m d c p' q' G)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : u ≤ p+p') (h₁ : v ≤ q+p') (h₂ : v ≤ q'+p) :
    Degree m d (b+c) u v (fun D => F D * G D) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨A,hA,k⟩ := hg
  have h₀ := productCost_pos m b
  have hL := productCost_pos m (d+b)
  have hR := productCost_pos m (d+c)
  let L := productCost m b * C * A
  let M := productCost m (d+b) * C * A
  let N := productCost m (d+c) * A * C
  have hl : 0 ≤ L := by unfold L; positivity
  have hm : 0 ≤ M := by unfold M; positivity
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨L+(M+N),by positivity,fun S P hP => ?_⟩
  have he := S.size
  apply ((h S P hP).mul hb hc (k S P hP)).mono
  · calc
      _ = L * S.E ^ (p+p') := by unfold L; rw [pow_add]; ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (by positivity))
        (pow_le_pow_of_le_one he S.small hu) (by positivity) (by positivity)
  calc
    _ = M * S.E ^ (q+p') + N * S.E ^ (q'+p) := by
      unfold M N
      rw [pow_add, pow_add]
      ring
    _ ≤ M * S.E^v + N * S.E^v := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he S.small h₁) hm)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he S.small h₂) hn)
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hl) (by positivity)

end Degree
end Vacuum.Repair
