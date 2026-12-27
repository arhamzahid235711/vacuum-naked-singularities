module

public import Vacuum.Repair.Variation

/-!
# Highest-derivative and increment bounds with a common coefficient
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair.Variation

variable {m : ℕ} {d : ℝ} {S : Stage m d} {b c C A D B : ℝ} {F G : Family}

theorem mul (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : Variation S b C A F) (hg : Variation S c D B G) :
    Variation S (b+c) (productCost m b * C * D)
      (productCost m (d+b) * A * D + productCost m (d+c) * B * C) (F*G) := by
  have hd := S.weight
  have h₁ := productCost_pos m (d+b)
  have h₂ := productCost_pos m (d+c)
  have hC := hf.nonneg
  have hD := hg.nonneg
  have hA := hf.pos
  have hB := hg.pos
  refine ⟨by positivity,fun n => (hf.base n).mul S.core hb (hg.base n),?_,
    fun hr => (hf.lower hr).mul S.core hd hb hc (hg.lower hr),?_⟩
  · intro n
    have H := (hf.delta n).mul S.core (add_nonneg hd hb) (hg.base (n+1))
    have J := (hg.delta n).mul S.core (add_nonneg hd hc) (hf.base n)
    rw [add_assoc d b c] at H
    rw [add_assoc d c b, add_comm c b] at J
    have hh := H.add J
    rw [show (F (n+1) - F n) * G (n+1) + (G (n+1) - G n) * F n =
          (F*G) (n+1) - (F*G) n by simp only [Pi.mul_apply]; ring] at hh
    exact hh.mono S.core (le_of_eq (by ring))
  intro w hw he
  have hr : 0 < S.r := he ▸ hw
  obtain ⟨L,hL⟩ := hf.top w hw he
  obtain ⟨M,hM⟩ := hg.top w hw he
  obtain ⟨N,hN⟩ := (hf.lower hr).mixed S.core hd hb hc (hg.lower hr) w hw he
  refine ⟨N + (productCost m (d+b) * L * D + productCost m (d+c) * M * C),
    fun n z hz => ?_⟩
  have H := (hL n z hz).mul S.core (add_nonneg hd hb) (hg.base n)
  have J := (hM n z hz).mul S.core (add_nonneg hd hc) (hf.base n)
  rw [add_assoc d b c] at H
  rw [add_assoc d c b, add_comm c b] at J
  have hh := (hN n).add (H.add J)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, sub_add_cancel] at hh
  exact hh.mono S.core (le_of_eq (by ring))

lemma sum {ι : Type*} (s : Finset ι) (F : ι → Family) (C A : ι → ℝ)
    (h : ∀ i ∈ s, Variation S b (C i) (A i) (F i)) :
    Variation S b (∑ i ∈ s, C i) (∑ i ∈ s, A i) (fun n x => ∑ i ∈ s, F i n x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Vacuum.Repair.Variation
