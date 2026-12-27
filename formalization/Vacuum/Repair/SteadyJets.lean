module

public import Vacuum.Repair.TickFields

/-!
# Uniform temporal Lipschitz estimates for all spatial derivatives of the right-hand side
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {T : ℝ}

def Steady (F : Fields (Tick T)) := ∀ w, StepBound (partJet w F)

namespace Steady
variable {F G : Fields (Tick T)}

lemma nice (h : Steady F) : Nice F := (h []).nice

lemma add (h : Steady F) (k : Steady G) : Steady (F+G) := by
  intro w
  rw [partJet_add h.nice k.nice]
  exact (h w).add (k w)

lemma mul (h : Steady F) (k : Steady G) : Steady (F*G) := by
  intro w
  exact StepBound.jet_product h.nice k.nice w (fun u v _ => (h u).mul (k v))

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Fields (Tick T))
    (h : ∀ i ∈ s, Steady (f i)) : Steady (fun q x => ∑ i ∈ s, f i q x) :=
  fun w => StepBound.jet_sum s f (fun i hi => (h i hi).nice) w fun i hi => h i hi w

lemma fixed {f : Scalar} (hf : Test f) : Steady (T := T) (fun _ => f) := by
  intro w
  have hw := hf.jets w
  exact ⟨⟨fun _ => hw.smooth,peak _,peak_nonneg hw.smooth.continuous hw.compact,
    fun _ => peak_bound hw.smooth.continuous hw.compact⟩,0,le_rfl,by simp [partJet]⟩

end Steady

variable {ι : Type*} [Fintype ι] {m : ℕ} {R r : ℝ} {U : Field ι} {L : Law ι r}

namespace Launch
variable (H : Launch L m R T U)

include H

lemma coeff_nice {f : State ι → ℝ} (hf : Coeff r f) :
    Nice (Ω := Tick T) (L.coefficient R U f) :=
  fun q => hf.comp (H.slice q.valid) (H.values q.valid)

lemma coeff_step {f : State ι → ℝ} (hf : Coeff r f) :
    StepBound (T := T) (L.coefficient R U f) := by
  obtain ⟨A,hA,ha⟩ := hf.bounded
  obtain ⟨B,hB,hb⟩ := hf.lip
  obtain ⟨C,hC,hc⟩ := H.state_advance []
  refine ⟨⟨H.coeff_nice hf,A,hA,fun q x => ha _ (H.values q.valid x)⟩,B*C,
    mul_nonneg hB hC,fun μ n hn x => ?_⟩
  apply (hb _ _ (H.values hn x) (H.values (μ.decrease hn) x)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (mul_nonneg hC μ.step_pos.le)).mpr
      (fun i => hc μ n hn i x)) hB

lemma coeff_chain {f : State ι → ℝ} (h : Coeff r f) (k : Index) :
    partJet (Ω := Tick T) [k] (L.coefficient R U f) = fun q x =>
      ∑ i, (L.coefficient R U (componentD f i) *
        partJet [k] (L.sample R U i) : Fields (Tick T)) q x :=
  funext fun q => h.chain (H.slice q.valid) (H.values q.valid) k

theorem coeff_steady {f : State ι → ℝ} (h : Coeff r f) (w : Word) :
    StepBound (T := T) (partJet w (L.coefficient R U f)) := by
  cases w using List.reverseRecOn with
  | nil => exact H.coeff_step h
  | append_singleton w k =>
    rw [partJet_append,H.coeff_chain h]
    apply StepBound.jet_sum Finset.univ
      (fun i => L.coefficient R U (componentD f i) * partJet [k] (L.sample R U i))
      (fun i _ => (H.coeff_nice (h.derivative i)).mul ((H.sampled i).jet [k]))
    intro i _
    apply StepBound.jet_product (H.coeff_nice (h.derivative i)) ((H.sampled i).jet [k])
    intro u v he
    rw [← partJet_append]
    exact (coeff_steady (h.derivative i) u).mul (H.sample_steps (v++[k]) i)
termination_by w.length
decreasing_by subst_vars; simp_all only [List.length_append,List.length_singleton];omega

theorem slope_steady (i : ι) : Steady (T := T) (L.slope R U i) := by
  have hg : Steady (T := T) (fun _ => gate (R/2)) :=
    Steady.fixed ⟨gate_smooth _,gate_compact (half_pos H.space)⟩
  have hA (k : Index) (j : ι) : Steady (T := T) (L.coefficient R U (L.A k i j)) :=
    H.coeff_steady (L.regularA k i j)
  have hc (k : Index) (j : ι) : Steady (T := T) (L.delta R U k j) :=
    fun w => H.delta_steps w k j
  have hb : Steady (T := T) (L.coefficient R U (L.B i)) := H.coeff_steady (L.regularB i)
  exact (Steady.sum Finset.univ
    (fun j q x => ∑ k, ((fun _ => gate (R/2)) * L.coefficient R U (L.A k i j) *
      L.delta R U k j : Fields (Tick T)) q x)
    (fun j _ => Steady.sum Finset.univ
      (fun k => (fun _ => gate (R/2)) * L.coefficient R U (L.A k i j) * L.delta R U k j)
      (fun k _ => (hg.mul (hA k j)).mul (hc k j)))).add (hg.mul hb)

end Launch

end Wave
end Vacuum.Repair
