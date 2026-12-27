module

public import Vacuum.Repair.Packet

/-!
# From the metric and second fundamental form to their differentiated slots

The index j counts derivatives available beyond the output order m.
Passing to a Cartesian derivative decreases j by one and increases the
physical weight by one, without changing any top-order coefficient.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {d : ℝ}

structure Component (S : Stage m d) (j : ℕ) (b : ℝ) (F : Family) : Prop where
  base : ∀ n, Weighted (m+j) S.α b S.a S.E (F n)
  delta : ∀ n, Weighted (m+j) S.α (d+b) S.a (S.incoming n) (F (n+1)-F n)
  smooth : 0 < S.r → SmoothFamily F
  lower : ∀ w : Word, 0 < w.length → w.length < S.r →
    Uniform (m+j) S.α S.a (d+b) (prolong w F)
  top : ∀ w : Word, 0 < w.length → w.length = S.r → ∃ B : ℝ,
    ∀ n z, S.budget n z → Weighted (m+j) S.α (d+b) S.a (B+z) (prolong w F n)

namespace Component

variable {S : Stage m d} {j : ℕ} {b : ℝ} {F : Family}

lemma vary (h : Component S j b F) : Variation S b S.E 1 F := by
  have hb (n) := (h.base n).lower (Nat.le_add_right m j)
  refine ⟨zero_le_one,hb,?_,?_,?_⟩
  · intro n
    rw [one_mul]
    exact (h.delta n).lower (Nat.le_add_right m j)
  · intro hr
    refine ⟨h.smooth hr,⟨S.E,hb⟩,?_⟩
    intro w hw he
    obtain ⟨A,hA⟩ := h.lower w hw he
    exact ⟨A,fun n => (hA n).lower (Nat.le_add_right m j)⟩
  intro w hw he
  obtain ⟨A,hA⟩ := h.top w hw he
  refine ⟨A,fun n z hz => ?_⟩
  rw [one_mul]
  exact (hA n z hz).lower (Nat.le_add_right m j)

lemma derivative (h : Component S (j+1) b F) (i : Index) :
    Component S j (b+1) (prolong [i] F) := by
  refine ⟨fun n => (h.base n).derivative i,?_,fun hr => (h.smooth hr).prolonged _,?_,?_⟩
  · intro n
    have hD (n) := (h.base n).regular.differentiable (by simp)
    change Weighted _ _ _ _ _ (diff i (F (n+1)) - diff i (F n))
    rw [← diff_sub (hD _) (hD _), ← add_assoc]
    exact (h.delta n).derivative i
  · intro w hw he
    obtain ⟨A,hA⟩ := h.lower w hw he
    refine ⟨A,fun n => ?_⟩
    change Weighted _ _ _ _ _ (jet w (diff i (F n)))
    rw [jet_comm_diff_smooth (h.smooth (by omega) n), ← add_assoc]
    exact (hA n).derivative i
  intro w hw he
  obtain ⟨A,hA⟩ := h.top w hw he
  refine ⟨A,fun n z hz => ?_⟩
  change Weighted _ _ _ _ _ (jet w (diff i (F n)))
  rw [jet_comm_diff_smooth (h.smooth (by omega) n), ← add_assoc]
  exact (hA n z hz).derivative i

end Component

structure Components (S : Stage m d) (P : ℕ → Data) : Prop where
  g : ∀ i j, Component S 2 0 (fun n => ((P n) - Data.flat).met i j)
  K : ∀ i j, Component S 1 1 (fun n => (P n).curv i j)

namespace Components
variable {S : Stage m d} {P : ℕ → Data}

lemma dg (h : Components S P) (p i j : Index) :
    Component S 1 1 (fun n => (P n).dg p i j) := by
  have H := h.g i j
  have he : prolong [p] (fun n => ((P n)-Data.flat).met i j) =
      fun n => (P n).dg p i j := by
    funext n
    have h₀ : Differentiable ℝ (Data.flat.met i j) := differentiable_const _
    have hd : Differentiable ℝ ((P n).met i j) := by
      have h₁ := (H.base n).regular.differentiable (by simp)
      have h₂ := h₁.add h₀
      simpa only [Data.met_sub, sub_add_cancel] using h₂
    change diff p ((P n).met i j - Data.flat.met i j) = _
    rw [diff_sub hd h₀, Data.met_flat, diff_const, sub_zero]
    rfl
  have HH := H.derivative p
  rw [zero_add, he] at HH
  exact HH

theorem sample (h : Components S P) : Sample S P := by
  refine ⟨fun i j => (h.g i j).vary, fun i j => (h.K i j).vary, fun p i j =>
    (h.dg p i j).vary,?_,?_⟩
  · intro p q i j
    have hh := ((h.dg q i j).derivative p).vary
    rw [one_add_one_eq_two] at hh
    exact hh
  intro p i j
  have hh := ((h.K i j).derivative p).vary
  rw [one_add_one_eq_two] at hh
  exact hh

end Components
end Vacuum.Repair
