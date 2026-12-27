module

public import Vacuum.Fixed.LinearRecord
import Mathlib.Tactic.Ring

/-!
# Construction of the two physical curl operators

The only linear equivalence used in this construction is the common
geometric change of scalar labels. No preassigned operator on the
unknown twist is required.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal
variable {k n : ℕ} {g : Profile} {r : Relabel} {p : ℝ}
    {e : Coeff ≃ₗ[ℝ] Coeff}

namespace MetricControl
variable (h : MetricControl k n g p) (hk : 7 ≤ k)
include h hk

theorem first : LinearRecord k (fun v => g.A (synthTwist k v)) := by
  refine ⟨fun _ => h.scalar.a_cont (synth_regular hk _),?_,?_,?_⟩
  · intro u v t ht
    obtain ⟨h₀,h₁,_⟩ := synth_add hk u v ht
    simp only [Profile.A,Twist.A,h₀,h₁]
    ring
  · intro a v t _
    obtain ⟨h₀,h₁,_⟩ := synth_smul k a v t
    simp only [Profile.A,Twist.A,h₀,h₁]
    ring
  intro v
  obtain ⟨c,hc,_⟩ := h.metric
  have hz := synth_target hk v
  have he := ((metric_first h.scalar h.even hc hz hk).lower_order (m := k) (by omega)).add
    (hz.estimate_roundA.lower_order (by omega))
  obtain ⟨a,ha,_⟩ := he.coeff
  exact ⟨a,ha.congr (fun _ _ => sub_add_cancel _ _)⟩

theorem second : LinearRecord k (fun v => g.B (synthTwist k v)) := by
  refine ⟨fun _ => h.scalar.b_cont (synth_regular hk _),?_,?_,?_⟩
  · intro u v t ht
    obtain ⟨_,h₁,h₂,h₃⟩ := synth_add hk u v ht
    simp only [Profile.B,Twist.B,Twist.D,h₁,h₂,h₃]
    ring
  · intro a v t _
    obtain ⟨_,h₁,h₂,h₃⟩ := synth_smul k a v t
    simp only [Profile.B,Twist.B,Twist.D,h₁,h₂,h₃]
    ring
  intro v
  obtain ⟨c,hc,hδ,_⟩ := h.metric
  have hz := synth_target hk v
  have he := (metric_high h.scalar h.even hc hz hk hδ).add hz.estimate_roundB
  obtain ⟨a,ha,_⟩ := he.coeff
  exact ⟨a,ha.congr (fun _ _ => sub_add_cancel _ _)⟩

def charts (h : MetricControl k n g p) (hk : 7 ≤ k) (e : Coeff ≃ₗ[ℝ] Coeff) : Charts :=
  ⟨(h.first hk).operator,(h.second hk).operator,e⟩

theorem recorded (he : Transport k r e) : Record k (h.charts hk e) g r :=
  ⟨(h.first hk).apply,(h.second hk).apply,he⟩

end MetricControl
end Vacuum.Fixed.Zonal
