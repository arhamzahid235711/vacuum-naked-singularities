module

public import Vacuum.Repair.Velocity

/-!
# Uniform temporal estimates for the discrete fields and their central differences
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

structure Tick (T : ℝ) where
  mesh : Mesh
  index : ℕ
  valid : mesh.time index ≤ T

namespace Tick

variable {T : ℝ}

def next (μ : Mesh) (n : ℕ) (hn : μ.time (n+1) ≤ T) : Tick T := ⟨μ,n+1,hn⟩
def prev (μ : Mesh) (n : ℕ) (hn : μ.time (n+1) ≤ T) : Tick T := ⟨μ,n,μ.decrease hn⟩

end Tick

variable {T : ℝ}

/-- The increment measured on each individual mesh has the size of a time step. -/
structure StepBound (F : Fields (Tick T)) : Prop extends SupBound F where
  advance : ∃ C ≥ (0:ℝ), ∀ (μ : Mesh) n (hn : μ.time (n+1) ≤ T) x,
    |F (Tick.next μ n hn) x - F (Tick.prev μ n hn) x| ≤ C*μ.step

namespace StepBound

variable {F G : Fields (Tick T)}

lemma zero : StepBound (0 : Fields (Tick T)) :=
  ⟨SupBound.zero, 0,le_rfl,by simp⟩

lemma add (h : StepBound F) (k : StepBound G) : StepBound (F+G) := by
  obtain ⟨A,hA,ha⟩ := h.advance
  obtain ⟨B,hB,hb⟩ := k.advance
  refine ⟨h.toSupBound.add k.toSupBound,A+B,add_nonneg hA hB,fun μ n hn x => ?_⟩
  simp only [Pi.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha _ _ _ _) (hb _ _ _ _))

lemma mul (h : StepBound F) (k : StepBound G) : StepBound (F*G) := by
  obtain ⟨A,hA,ha⟩ := h.advance
  obtain ⟨B,hB,hb⟩ := k.advance
  obtain ⟨C,hC,hc⟩ := h.estimate
  obtain ⟨D,hD,hd⟩ := k.estimate
  refine ⟨h.toSupBound.mul k.toSupBound,A*D+C*B,by positivity,fun μ n hn x => ?_⟩
  let u := Tick.next μ n hn
  let v := Tick.prev μ n hn
  change |F u x * G u x-F v x * G v x| ≤ _
  rw [show F u x*G u x-F v x*G v x = (F u x-F v x)*G u x + F v x*(G u x-G v x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add
    (mul_le_mul (ha μ n hn x) (hd u x) (abs_nonneg _) (mul_nonneg hA μ.step_pos.le))
    (mul_le_mul (hc v x) (hb μ n hn x) (abs_nonneg _) hC)).trans
  exact le_of_eq (by ring)

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Fields (Tick T))
    (h : ∀ i ∈ s, StepBound (f i)) : StepBound (fun q x => ∑ i ∈ s, f i q x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma jet_product (hf : Nice F) (hg : Nice G) (w : Word)
    (h : ∀ u v : Word, u.length+v.length = w.length →
      StepBound (partJet u F * partJet v G)) :
    StepBound (partJet w (F*G)) :=
  estimate_product StepBound.add hf hg w h

lemma jet_sum {ι : Type*} (s : Finset ι) (f : ι → Fields (Tick T))
    (hf : ∀ i ∈ s, Nice (f i)) (w : Word)
    (h : ∀ i ∈ s, StepBound (partJet w (f i))) :
    StepBound (partJet w (fun q x => ∑ i ∈ s, f i q x)) := by
  rw [partJet_sum s f hf]
  exact StepBound.sum _ (fun i => partJet w (f i)) h

lemma forward (h : StepBound F) :
    ∃ C ≥ (0:ℝ), ∀ (μ : Mesh) n m (hn : μ.time n ≤ T) (hm : μ.time m ≤ T),
      m ≤ n → ∀ x, |F ⟨μ,n,hn⟩ x-F ⟨μ,m,hm⟩ x| ≤ C*(μ.time n-μ.time m) := by
  obtain ⟨C,hC,hb⟩ := h.advance
  refine ⟨C,hC,fun μ n m hn hm hle x => ?_⟩
  induction n,hle using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    apply (abs_sub_le _ (F (Tick.prev μ n hn) x) _).trans
    exact (add_le_add (hb μ n hn x) (ih (μ.decrease hn))).trans
      (le_of_eq (by rw [μ.time_succ];ring))

lemma lipschitz (h : StepBound F) :
    ∃ C ≥ (0:ℝ), ∀ (μ : Mesh) n m (hn : μ.time n ≤ T) (hm : μ.time m ≤ T) x,
      |F ⟨μ,n,hn⟩ x-F ⟨μ,m,hm⟩ x| ≤ C*|μ.time n-μ.time m| := by
  obtain ⟨C,hC,hb⟩ := h.forward
  refine ⟨C,hC,fun μ n m hn hm x => ?_⟩
  rcases le_total m n with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr (μ.monotone he))]
    exact hb μ n m hn hm he x
  rw [abs_sub_comm,abs_sub_comm (μ.time n),abs_of_nonneg (sub_nonneg.mpr (μ.monotone he))]
  exact hb μ m n hm hn he x

end StepBound

end Wave
end Vacuum.Repair
