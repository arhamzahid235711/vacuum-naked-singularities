module

public import Vacuum.Repair.SourceControl

/-!
# Isolating and controlling the exact top derivative of one localized transport term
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

def cutoff : Fields (Batch ι p R r M) := fun _ => gate (R/2)

def localCoeff (f : State ι → ℝ) : Fields (Batch ι p R r M) := cutoff * eval f

def transport (f : State ι → ℝ) (k : Index) (i : ι) : Fields (Batch ι p R r M) :=
  localCoeff f * centralField k i

def principal (f : State ι → ℝ) (k : Index) (i : ι) (w : Word) :
    Fields (Batch ι p R r M) := localCoeff f * partJet w (centralField k i)

lemma cut_nice : Nice (Ω := Batch ι p R r M) cutoff := fun _ => gate_smooth _

lemma cut_sup (hR : 0 < R) (w : Word) : SupBound (Ω := Batch ι p R r M) (partJet w cutoff) := by
  have ht := jet_smooth (gate_smooth (R/2)) w
  have hc := jet_compact (gate_compact (half_pos hR)) w
  exact ⟨cut_nice.jet _,peak _,peak_nonneg ht.continuous hc,fun _ => peak_bound ht.continuous hc⟩

lemma local_nice (h : Coeff r f) : Nice (Ω := Batch ι p R r M) (localCoeff f) :=
  cut_nice.mul (eval_nice h)

lemma transport_nice (h : Coeff r f) (k : Index) (i : ι) :
    Nice (Ω := Batch ι p R r M) (transport f k i) :=
  (local_nice h).mul (central_nice k i)

lemma local_sup (hR : 0 < R) (h : Coeff r f) (w : Word) (hw : w.length+3 ≤ p) :
    SupBound (Ω := Batch ι p R r M) (partJet w (localCoeff f)) := by
  apply SupBound.jet_product cut_nice (eval_nice h)
  intro u v he
  exact (cut_sup hR u).mul (eval_sup h v (by omega))

lemma local_source (hp : 7 ≤ p) (hR : 0 < R) (h : Coeff r f) (h₀ : f 0 = 0)
    (w : Word) (hw : w.length ≤ p) :
    Controlled (Ω := Batch ι p R r M) energyScale (partJet w (localCoeff f)) := by
  apply Controlled.jet_product cut_nice (eval_nice h)
  intro u v he
  exact (eval_source hp h h₀ v (by omega)).mul_left (cut_sup hR u)

theorem local_commutator (hp : 7 ≤ p) (hR : 0 < R) (h : Coeff r f)
    (k : Index) (i : ι) (w : Word) (hw : w.length ≤ p) :
    Controlled (Ω := Batch ι p R r M) energyScale
      (partJet w (transport f k i) - principal f k i w) := by
  have hh : Controlled (Ω := Batch ι p R r M) energyScale
      (partJet w (cutoff * (eval f*centralField k i)) -
        cutoff * partJet w (eval f*centralField k i)) := by
    apply Controlled.jet_commutator cut_nice ((eval_nice h).mul (central_nice k i))
    intro u v he hu
    exact (eval_transport_lower hp h k i v (by omega)).mul_left (cut_sup hR u)
  have hi := (eval_commutator (R := R) (M := M) hp h k i w hw).mul_left (cut_sup hR [])
  change Controlled energyScale (cutoff * (partJet w (eval f*centralField k i) -
      eval f * partJet w (centralField k i)) : Fields (Batch ι p R r M)) at hi
  rw [mul_sub] at hi
  have ht := hh.add hi
  rw [sub_add_sub_cancel] at ht
  rw [transport,principal,localCoeff,mul_assoc,mul_assoc]
  exact ht

lemma principal_crude (hp : 7 ≤ p) (hR : 0 < R) (h : Coeff r f)
    (k : Index) (i : ι) (w : Word) (hw : w.length ≤ p) :
    Controlled (Ω := Batch ι p R r M) crudeScale (principal f k i w) :=
  (central_crude k i w hw).mul_left (local_sup hR h [] (by simp;omega))

theorem transport_crude (hp : 7 ≤ p) (hR : 0 < R) (h : Coeff r f)
    (k : Index) (i : ι) (w : Word) (hw : w.length ≤ p) :
    Controlled (Ω := Batch ι p R r M) crudeScale (partJet w (transport f k i)) := by
  have hh := ((local_commutator (R := R) (M := M) hp hR h k i w hw).mono scale_le).add
    (principal_crude hp hR h k i w hw)
  rwa [sub_add_cancel] at hh

end Batch

end Wave
end Vacuum.Repair
