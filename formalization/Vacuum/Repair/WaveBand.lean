module

public import Vacuum.Repair.WaveModel

/-!
# A certified state ball with smooth coefficients and uniform signal speed
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {Q : Model ι} {r : ℝ} {u : State (Node ι)}

structure Suitable (Q : Model ι) (u : State (Node ι)) : Prop where
  positive : Admissible (Q.C (position u))
  shift : ∀ k, ContDiffAt ℝ ∞ (fun v => Q.B v k) (position u)
  spatial : ∀ k l, ContDiffAt ℝ ∞ (fun v => Q.C v k l) (position u)
  force : ∀ i, ContDiffAt ℝ ∞ (Q.F i) (inputs u)
  signal : Signal 2 (block (Q.B (position u)) (Q.C (position u)))

structure Band (Q : Model ι) (r : ℝ) : Prop where
  background : Background Q
  radius : 0 < r
  valid : ∀ u, ‖u‖ ≤ r → Suitable Q u

theorem Background.admissible (h : Background Q) :
    ∀ᶠ v in 𝓝 (0 : State ι), Admissible (Q.C v) := by
  have hp : Admissible (Q.C 0) := h.flatC.symm ▸ eye_admissible
  have hw : ∀ᶠ v in 𝓝 (0 : State ι), ∀ d, 0 < weight (Q.C v) d :=
    eventually_all.mpr fun d =>
      (weight_regular (F:=Q.C) h.base.self_of_nhds.2.2 d).continuousAt.eventually (lt_mem_nhds (hp.2 d))
  filter_upwards [h.base,hw] with v hv hw'
  exact ⟨hv.1,hw'⟩

theorem Background.suitable (h : Background Q) : ∀ᶠ u in 𝓝 (0 : State (Node ι)), Suitable Q u := by
  have hp : Tendsto position (𝓝 (0 : State (Node ι))) (𝓝 (0 : State ι)) :=
    (smooth_part _).continuous.continuousAt
  have hi : Tendsto inputs (𝓝 (0 : State (Node ι))) (𝓝 (0 : Inputs ι)) := by
    rw [← inputs_zero]
    exact smooth_inputs.continuous.continuousAt
  have hs : ∀ᶠ v in 𝓝 (0 : State ι), Signal 2 (block (Q.B v) (Q.C v)) :=
    signal_near (F:=fun v => block (Q.B v) (Q.C v)) (fun k i j =>
      (regular_block h.base.self_of_nhds.2.1 h.base.self_of_nhds.2.2
        h.admissible.self_of_nhds k i j).continuousAt) (by simp [h.flatB,h.flatC])
  filter_upwards [hp.eventually h.base,hp.eventually h.admissible,
    hi.eventually h.regular,hp.eventually hs] with u hu ha hi' hs'
  exact ⟨ha,hu.2.1,hu.2.2,hi',hs'⟩

theorem Background.band_with {P : State (Node ι) → Prop} (h : Background Q)
    (hp : ∀ᶠ y in 𝓝 0, P y) :
    ∃ r, Band Q r ∧ ∀ y, ‖y‖ ≤ r → P y := by
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp (h.suitable.and hp)
  have hh (y : State (Node ι)) (hy : ‖y‖ ≤ a/2) : Suitable Q y ∧ P y :=
    hb (by rw [mem_ball,dist_zero_right]; exact hy.trans_lt (half_lt_self ha))
  exact ⟨a/2,⟨h,half_pos ha,fun y hy => (hh y hy).1⟩,fun y hy => (hh y hy).2⟩

theorem Background.band (h : Background Q) : ∃ r, Band Q r := by
  obtain ⟨r,hr,_⟩ := h.band_with (P:=fun _ => True) (Eventually.of_forall (fun _ => trivial))
  exact ⟨r,hr⟩

end Hyper
end Vacuum.Repair
