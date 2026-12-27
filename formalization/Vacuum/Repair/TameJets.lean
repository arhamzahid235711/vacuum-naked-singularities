module

public import Vacuum.Repair.Batch

/-!
# Tame estimates for arbitrary smooth nonlinear coefficients
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

namespace Batch

variable {ι : Type*} [Fintype ι] {p : ℕ} {R r M : ℝ} {f : State ι → ℝ}

theorem eval_sup {f : State ι → ℝ} (h : Coeff r f) (w : Word) (hw : w.length+3 ≤ p) :
    SupBound (Ω := Batch ι p R r M) (partJet w (eval f)) := by
  cases w using List.reverseRecOn with
  | nil =>
    obtain ⟨C,hC,hb⟩ := h.bounded
    exact ⟨eval_nice h,C,hC,fun q x => hb _ (q.range x)⟩
  | append_singleton w k =>
    rw [partJet_append,eval_chain h]
    apply SupBound.jet_sum Finset.univ
      (fun i => eval (componentD f i) * partJet [k] (field i))
      (fun i _ => (eval_nice (h.derivative i)).mul ((field_nice i).jet [k]))
    intro i _
    apply SupBound.jet_product (eval_nice (h.derivative i)) ((field_nice i).jet [k])
    intro u v he
    rw [← partJet_append]
    simp only [List.length_append,List.length_singleton] at hw
    exact (eval_sup (h.derivative i) u (by omega)).mul
      (field_sup i (v++[k]) (by simp;omega))
termination_by w.length
decreasing_by subst_vars; simp_all only [List.length_append,List.length_singleton];omega

theorem eval_high {f : State ι → ℝ} (hp : 7 ≤ p) (h : Coeff r f) (w : Word) (hw : w.length ≤ p)
    (hw' : 0 < w.length) :
    Controlled (Ω := Batch ι p R r M) energyScale (partJet w (eval f)) := by
  cases w using List.reverseRecOn with
  | nil => simp at hw'
  | append_singleton w k =>
    rw [partJet_append,eval_chain h]
    apply Controlled.jet_sum Finset.univ
      (fun i => eval (componentD f i) * partJet [k] (field i))
      (fun i _ => (eval_nice (h.derivative i)).mul ((field_nice i).jet [k]))
    intro i _
    apply Controlled.jet_product (eval_nice (h.derivative i)) ((field_nice i).jet [k])
    intro u v he
    rw [← partJet_append]
    simp only [List.length_append,List.length_singleton] at hw
    by_cases hu : u.length+3 ≤ p
    · exact (field_control i _ (by simp;omega)).mul_left (eval_sup (h.derivative i) u hu)
    exact (eval_high hp (h.derivative i) u (by omega) (by omega)).mul
      (field_sup i (v++[k]) (by simp;omega))
termination_by w.length
decreasing_by subst_vars; simp_all only [List.length_append,List.length_singleton];omega

theorem eval_commutator (hp : 7 ≤ p) (h : Coeff r f)
    (k : Index) (i : ι) (w : Word) (hw : w.length ≤ p) :
    Controlled (Ω := Batch ι p R r M) energyScale
      (partJet w (eval f*centralField k i) - eval f * partJet w (centralField k i)) := by
  apply Controlled.jet_commutator (eval_nice h) (central_nice k i)
  intro u v he hu
  by_cases hs : u.length+3 ≤ p
  · exact (central_control k i v (by omega)).mul_left (eval_sup h u hs)
  exact (eval_high hp h u (by omega) hu).mul (central_sup_bound k i v (by omega))

theorem eval_transport_lower (hp : 7 ≤ p) (h : Coeff r f)
    (k : Index) (i : ι) (w : Word) (hw : w.length < p) :
    Controlled (Ω := Batch ι p R r M) energyScale (partJet w (eval f*centralField k i)) := by
  have hh := (eval_commutator (R := R) (M := M) hp h k i w hw.le).add
    ((central_control k i w hw).mul_left (eval_sup h [] (by simp;omega)))
  rwa [show ∀ F : Fields (Batch ι p R r M), partJet [] F = F from fun _ => rfl,sub_add_cancel] at hh

end Batch

end Wave
end Vacuum.Repair
