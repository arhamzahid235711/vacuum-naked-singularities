module

public import Vacuum.Repair.Tick

/-!
# Every spatial derivative of the state and of the differentiated state is equicontinuous in time
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {m : ℕ} {R r T : ℝ} {U : Field ι} {L : Law ι r}

namespace Law
variable (L)

def state (R : ℝ) (U : Field ι) (q : Tick T) := L.path R U q.mesh q.index

def sample (R : ℝ) (U : Field ι) (i : ι) : Fields (Tick T) := fun q => L.state R U q i

def slope (R : ℝ) (U : Field ι) (i : ι) : Fields (Tick T) :=
  fun q => L.rhs R q.mesh.τ (L.state R U q) i

def delta (R : ℝ) (U : Field ι) (k : Index) (i : ι) : Fields (Tick T) :=
  fun q => central q.mesh.τ k (L.state R U q i)

def coefficient (R : ℝ) (U : Field ι) (f : State ι → ℝ) : Fields (Tick T) :=
  fun q => f ∘ atPoint (L.state R U q)

end Law

namespace Launch
variable (H : Launch L m R T U)

include H

lemma sampled (i : ι) : Nice (Ω := Tick T) (L.sample R U i) :=
  fun q => (H.slice q.valid).smooth i

lemma differentiated (k : Index) (i : ι) : Nice (Ω := Tick T) (L.delta R U k i) :=
  fun q => (((H.slice q.valid).test i).central q.mesh.τ k).smooth

lemma slope_nice (i : ι) : Nice (Ω := Tick T) (L.slope R U i) :=
  fun q => (L.rhs_slice H.space (H.slice q.valid) (H.values q.valid) _).smooth i

lemma state_step (w : Word) (μ : Mesh) (n : ℕ) (hn : μ.time (n+1) ≤ T) (i : ι) :
    partJet w (L.sample R U i) (Tick.next μ n hn) -
      partJet w (L.sample R U i) (Tick.prev μ n hn) =
      (μ.s*μ.step) • partJet w (L.slope R U i) (Tick.prev μ n hn) := by
  change jet w (L.path R U μ (n+1) i) - jet w (L.path R U μ n i) = _
  rw [H.jet_update μ n (μ.decrease hn),add_sub_cancel_left]
  rfl

lemma state_advance (w : Word) :
    ∃ A ≥ (0:ℝ), ∀ (μ : Mesh) n (hn : μ.time (n+1) ≤ T) i x,
      |partJet w (L.sample R U i) (Tick.next μ n hn) x -
       partJet w (L.sample R U i) (Tick.prev μ n hn) x| ≤ A*μ.step := by
  obtain ⟨A,hA,ha⟩ := H.velocities w
  refine ⟨A,hA,fun μ n hn i x => ?_⟩
  rw [← Pi.sub_apply,H.state_step,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,
    abs_of_pos μ.step_pos,mul_comm A]
  exact mul_le_mul (mul_le_of_le_one_left μ.step_pos.le μ.speed)
    (ha μ n (μ.decrease hn) i x) (abs_nonneg _) μ.step_pos.le

theorem sample_steps (w : Word) (i : ι) :
    StepBound (T := T) (partJet w (L.sample R U i)) := by
  obtain ⟨A,hA,ha⟩ := H.jets w
  obtain ⟨B,hB,hb⟩ := H.state_advance w
  exact ⟨⟨(H.sampled i).jet w,A,hA,fun q => ha _ _ q.valid i⟩,
    B,hB,fun μ n hn => hb μ n hn i⟩

lemma delta_jet (w : Word) (k : Index) (i : ι) (q : Tick T) :
    partJet w (L.delta R U k i) q =
      central q.mesh.τ k (partJet w (L.sample R U i) q) :=
  central_jet ((H.slice q.valid).smooth i) q.mesh.τ k w

theorem delta_steps (w : Word) (k : Index) (i : ι) :
    StepBound (T := T) (partJet w (L.delta R U k i)) := by
  obtain ⟨A,hA,ha⟩ := H.jets (k::w)
  obtain ⟨B,hB,hb⟩ := H.state_advance (k::w)
  refine ⟨⟨(H.differentiated k i).jet w,A,hA,fun q x => ?_⟩,
    B,hB,fun μ n hn x => ?_⟩
  · rw [H.delta_jet]
    exact central_sup (((H.sampled i).jet w q).differentiable (by simp))
      (ha _ _ q.valid i) q.mesh.pos x
  let t := Tick.next μ n hn
  let s := Tick.prev μ n hn
  let f := partJet w (L.sample R U i) t
  let g := partJet w (L.sample R U i) s
  have hf : Differentiable ℝ f := ((H.sampled i).jet w t).differentiable (by simp)
  have hg : Differentiable ℝ g := ((H.sampled i).jet w s).differentiable (by simp)
  have he : ∀ x, |diff k (f-g) x| ≤ B*μ.step := by
    intro y
    rw [diff_sub hf hg]
    exact hb μ n hn i y
  rw [H.delta_jet,H.delta_jet]
  change |central μ.τ k f x-central μ.τ k g x| ≤ _
  have hi : central μ.τ k f x-central μ.τ k g x = central μ.τ k (f-g) x := by
    simp only [central_apply,Pi.sub_apply]
    ring
  rw [hi]
  exact central_sup (hf.sub hg) he μ.pos x

end Launch

end Wave
end Vacuum.Repair
