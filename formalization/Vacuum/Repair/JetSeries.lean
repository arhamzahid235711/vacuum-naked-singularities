module

public import Vacuum.Repair.Cartesian
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiating uniformly summable Cartesian series
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

structure JetSeries (m : ℕ) (F : ℕ → Scalar) : Prop where
  regular : ∀ n, ContDiff ℝ m (F n)
  majorant : ∀ w : Word, w.length ≤ m → ∃ M : ℕ → ℝ, Summable M ∧
    ∀ n x, ‖jet w (F n) x‖ ≤ M n

namespace JetSeries

def total (F : ℕ → Scalar) (w : Word) : Scalar := fun x => ∑' n, jet w (F n) x

variable {m : ℕ} {F : ℕ → Scalar} (h : JetSeries m F)

include h

lemma summable (w : Word) (hw : w.length ≤ m) (x : Space) :
    Summable fun n => jet w (F n) x := by
  obtain ⟨M,hM,hB⟩ := h.majorant w hw
  exact .of_norm_bounded hM fun n => hB n x

lemma continuous (w : Word) (hw : w.length ≤ m) : Continuous (total F w) := by
  obtain ⟨M,hM,hB⟩ := h.majorant w hw
  exact continuous_tsum (fun n => jet_continuous (h.regular n) w hw) hM hB

lemma gradient (w : Word) (hw : w.length < m) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n x, ‖fderiv ℝ (jet w (F n)) x‖ ≤ M n := by
  choose M hs hb using fun i => h.majorant (i::w) hw
  exact ⟨fun n => ∑ i, M i n, summable_sum (fun i _ => hs i),
    fun n x => diff_norm_le _ _ (fun i => M i n) (fun i => hb i n x)⟩

lemma derivative (w : Word) (hw : w.length < m) (x : Space) :
    HasFDerivAt (total F w) (∑' n, fderiv ℝ (jet w (F n)) x) x := by
  obtain ⟨M,hM,hB⟩ := h.gradient w hw
  exact hasFDerivAt_tsum (f := fun n => jet w (F n)) hM
    (fun n y => (jet_differentiable (h.regular n) w hw y).hasFDerivAt)
    hB (h.summable w hw.le x) x

lemma diff_total (w : Word) (hw : w.length < m) (i : Index) :
    diff i (total F w) = total F (i::w) := by
  funext x
  unfold diff
  rw [(h.derivative w hw x).fderiv]
  obtain ⟨M,hM,hB⟩ := h.gradient w hw
  have hs : Summable fun n => fderiv ℝ (jet w (F n)) x :=
    .of_norm_bounded hM fun n => hB n x
  exact (hasSum_apply hs.hasSum (axis i)).tsum_eq.symm

lemma jets (w : Word) (hw : w.length ≤ m) :
    jet w (total F []) = total F w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons] at hw
    rw [jet_cons, ih (by omega), h.diff_total w hw i]

lemma contDiff : ContDiff ℝ m (total F []) := by
  refine contDiff_of_jets ?_ ?_
  · intro w hw
    rw [h.jets w hw]
    exact h.continuous w hw
  intro w hw
  rw [h.jets w hw.le]
  exact fun x => (h.derivative w hw x).differentiableAt

lemma jets_sum (w : Word) (hw : w.length ≤ m) (x : Space) :
    HasSum (fun n => jet w (F n) x) (jet w (total F []) x) := by
  rw [h.jets w hw]
  exact (h.summable w hw x).hasSum

lemma limit (x : Space) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, F n x) atTop (𝓝 (total F [] x)) :=
  (h.jets_sum [] (by simp) x).tendsto_sum_nat

lemma lap_limit (hm : 2 ≤ m) (x : Space) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, lap (F n) x) atTop (𝓝 (lap (total F []) x)) := by
  have hh (i : Index) := h.jets_sum [i,i] hm x
  exact (hasSum_sum (f := fun i n => jet [i,i] (F n) x) (a := fun i => jet [i,i] (total F []) x)
    (s := Finset.univ) (fun i _ => hh i)).tendsto_sum_nat

end JetSeries
end Vacuum.Repair
