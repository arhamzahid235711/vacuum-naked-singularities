module

public import Vacuum.Repair.SteadyJets

/-!
# A second-order Taylor estimate in time at arbitrary mesh nodes
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {T : ℝ} {F G : Fields (Tick T)}

def DifferenceLaw (F G : Fields (Tick T)) : Prop :=
  ∀ (μ : Mesh) n (hn : μ.time (n+1) ≤ T),
    F (Tick.next μ n hn) - F (Tick.prev μ n hn) = (μ.s*μ.step) • G (Tick.prev μ n hn)

namespace DifferenceLaw

lemma forward (h : DifferenceLaw F G) (μ : Mesh) (n m : ℕ)
    (hn : μ.time n ≤ T) (hm : μ.time m ≤ T) (hle : m ≤ n) (x : Space)
    (a B : ℝ) (hb : ∀ k (hk : μ.time k ≤ T), m ≤ k → k ≤ n → |G ⟨μ,k,hk⟩ x - a| ≤ B) :
    |F ⟨μ,n,hn⟩ x - F ⟨μ,m,hm⟩ x - μ.s*(μ.time n-μ.time m)*a| ≤
      B*(μ.time n-μ.time m) := by
  induction n,hle using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h' := μ.decrease hn
    have hi := ih h' (fun k hk hl hr => hb k hk hl (hr.trans (Nat.le_succ _)))
    have he := congrFun (h μ n hn) x
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Tick.next,Tick.prev] at he
    have hstep : |μ.s*μ.step*(G ⟨μ,n,h'⟩ x-a)| ≤ B*μ.step := by
      rw [abs_mul,abs_mul,abs_of_pos μ.step_pos,mul_comm B]
      exact mul_le_mul (mul_le_of_le_one_left μ.step_pos.le μ.speed)
        (hb n h' hmn (Nat.le_succ _)) (abs_nonneg _) μ.step_pos.le
    have hs : F ⟨μ,n+1,hn⟩ x - F ⟨μ,m,hm⟩ x - μ.s*(μ.time (n+1)-μ.time m)*a =
        F ⟨μ,n,h'⟩ x - F ⟨μ,m,hm⟩ x - μ.s*(μ.time n-μ.time m)*a +
          μ.s*μ.step*(G ⟨μ,n,h'⟩ x-a) := by
      rw [μ.time_succ]
      linear_combination he
    rw [hs]
    apply (abs_add_le _ _).trans
    exact (add_le_add hi hstep).trans (le_of_eq (by rw [μ.time_succ]; ring))

theorem taylor (h : DifferenceLaw F G) (hg : StepBound G) :
    ∃ C ≥ (0:ℝ), ∀ (μ : Mesh) n m (hn : μ.time n ≤ T) (hm : μ.time m ≤ T) (x : Space),
      |F ⟨μ,n,hn⟩ x - F ⟨μ,m,hm⟩ x - μ.s*(μ.time n-μ.time m)*G ⟨μ,m,hm⟩ x| ≤
        C*(μ.time n-μ.time m)^2 := by
  obtain ⟨C,hC,hb⟩ := hg.lipschitz
  refine ⟨C,hC,fun μ n m hn hm x => ?_⟩
  rcases le_total m n with hle | hle
  · rw [sq,← mul_assoc C]
    apply h.forward μ n m hn hm hle x
    intro k hk hl hr
    apply (hb μ k m hk hm x).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (μ.monotone hl))]
    exact mul_le_mul_of_nonneg_left (by linarith [μ.monotone hr]) hC
  rw [show F ⟨μ,n,hn⟩ x-F ⟨μ,m,hm⟩ x-μ.s*(μ.time n-μ.time m)*G ⟨μ,m,hm⟩ x =
       -(F ⟨μ,m,hm⟩ x-F ⟨μ,n,hn⟩ x-μ.s*(μ.time m-μ.time n)*G ⟨μ,m,hm⟩ x) by ring,
    abs_neg,← neg_sub (μ.time m),neg_sq,sq,← mul_assoc C]
  apply h.forward μ m n hm hn hle x
  intro k hk hl hr
  apply (hb μ k m hk hm x).trans
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (μ.monotone hr))]
  exact mul_le_mul_of_nonneg_left (by linarith [μ.monotone hl]) hC

end DifferenceLaw

lemma Launch.derivative_law {ι : Type*} [Fintype ι] {m : ℕ} {R r : ℝ}
    {U : Field ι} {L : Law ι r} (H : Launch L m R T U) (i : ι) (w : Word) :
    DifferenceLaw (T := T) (partJet w (L.sample R U i)) (partJet w (L.slope R U i)) :=
  fun μ n hn => H.state_step w μ n hn i

end Wave
end Vacuum.Repair
