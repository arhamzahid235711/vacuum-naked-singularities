module

public import Vacuum.Repair.BackgroundWave

/-!
# Smoothness and symmetry of the time-dependent reduction on open neighborhoods
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

variable {ι : Type} [Fintype ι] {w : Level ι} {Q : Equation ι}

lemma smooth_head (a : Mark) : ContDiff ℝ ∞ (fun w : Level ι => head a w.2) :=
  contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ => ℝ) (i,a)).comp contDiff_snd

lemma smooth_base : ContDiff ℝ ∞ (base (ι:=ι)) :=
  contDiff_fst.prodMk (smooth_head _)

namespace Equation

namespace principal

variable (h : Q.principal (base w))
include h

lemma left (d k : Index) : ContDiffAt ℝ ∞ (fun u => Q.L d k (base u)) w :=
  (h.2.frame_reg d k).comp w smooth_base.contDiffAt

lemma right (k d : Index) : ContDiffAt ℝ ∞ (fun u => Q.R k d (base u)) w :=
  (h.2.dual_reg k d).comp w smooth_base.contDiffAt

lemma slope_reg (a : Axis) : ContDiffAt ℝ ∞ (fun u => Q.slope u a) w := by
  cases a with
  | none => exact (smooth_head tSlot).contDiffAt
  | some k =>
    exact contDiffAt_pi.mpr fun i => ContDiffAt.sum (s := Finset.univ) fun d _ =>
      (h.right k d).mul (contDiffAt_pi.mp (smooth_head (dSlot d)).contDiffAt i)

lemma jet_reg : ContDiffAt ℝ ∞ Q.jetAt w :=
  contDiffAt_fst.prodMk ((smooth_head qSlot).contDiffAt.prodMk (contDiffAt_pi.mpr h.slope_reg))

lemma vary_reg (d j : Index) (a : Axis) : ContDiffAt ℝ ∞ (Q.vary d j a) w :=
  (((h.2.frame_reg d j).fderiv_right (m:=∞) (by simp)).comp w
    smooth_base.contDiffAt).clm_apply (contDiffAt_const.prodMk (h.slope_reg a))

lemma lower_reg (d : Index) (a : Axis) (i : ι) : ContDiffAt ℝ ∞ (Q.lower d a i) w :=
  ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (h.vary_reg d j a).mul (contDiffAt_pi.mp (h.slope_reg (some j)) i)

lemma adjust_reg (i : ι) : ContDiffAt ℝ ∞ (Q.adjust i) w :=
  ContDiffAt.sum (s := Finset.univ) fun d _ => ContDiffAt.sum (s := Finset.univ) fun k _ =>
    (h.left d k).mul (h.lower_reg d (some k) i)

lemma matrix_reg (k : Index) (a b : Mark) :
    ContDiffAt ℝ ∞ (fun y => matrix (Q.B (base y)) (Tri.frame (Q.C (base y))) k a b) w := by
  rcases a with _|(_|d) <;> rcases b with _|(_|d)
  all_goals try exact contDiffAt_const
  · exact contDiffAt_const.mul ((h.1 k).comp w smooth_base.contDiffAt)
  · exact h.left d k
  exact h.left d k

lemma A_reg (k : Index) (i j : Slot ι) : ContDiffAt ℝ ∞ (Q.A k i j) w := by
  classical
  change ContDiffAt ℝ ∞ (fun y => Q.A k i j y) w
  by_cases he : i.1 = j.1
  · simp only [A,he,↓reduceIte]
    exact h.matrix_reg k _ _
  simp only [A,he,↓reduceIte]
  exact contDiffAt_const

end principal

lemma suitable.source_reg (h : Q.suitable w) (i : Slot ι) : ContDiffAt ℝ ∞ (Q.source i) w := by
  rcases i with ⟨i,_|(_|d)⟩
  · exact contDiffAt_pi.mp (smooth_head tSlot).contDiffAt i
  · exact ((h.2 i).comp w h.1.jet_reg).sub (h.1.adjust_reg i)
  exact h.1.lower_reg d none i

lemma suitable.smooth (h : Q.suitable w) : Q.system.smooth w :=
  ⟨fun k i j => ⟨h.1.A_reg k i j,Q.symm k i j w⟩,h.source_reg⟩

namespace Background

variable {p : Event} (h : Q.Background p)
include h

theorem nearby : ∀ᶠ v in 𝓝 (p,(0 : State ι)), Q.principal v := by
  have h₀ : Tri.Smooth Q.C (p,0) := ⟨h.leading.self_of_nhds.2.2,h.positive.good⟩
  filter_upwards [h.leading,h₀.neighborhood (h.leading.mono fun _ hv => hv.1)] with v hv hs
  exact ⟨hv.2.1,⟨hv.2.2,hs⟩⟩

theorem valid : ∀ᶠ w in 𝓝 (p,(0 : State (Slot ι))), Q.suitable w := by
  have hh : ∀ᶠ w in 𝓝 (p,(0 : State (Slot ι))), Q.principal (base w) :=
    smooth_base.continuous.continuousAt.eventually h.nearby
  have hf := hh.self_of_nhds.jet_reg.continuousAt.tendsto
  rw [jet_zero] at hf
  exact hh.and (hf.eventually h.regular)

theorem lawful : Q.system.regular p :=
  ⟨h.valid.mono fun _ hw => hw.smooth,
    h.stationary.mono fun _ hz => Q.source_zero hz⟩

end Background
end Equation
end LocalWave
end Vacuum.Repair
