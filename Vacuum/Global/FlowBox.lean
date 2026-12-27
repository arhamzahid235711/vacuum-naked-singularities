module

public import Vacuum.Global.ChartControl
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Concatenating a finite family of controlled trajectories

For a finite family of free starting velocities in a chart, vary each
positive travel time independently. The order of the segments can be
chosen by finite induction. The approximation error is uniform over the
whole parameter cube, including its boundary.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

variable {ι X E : Type*} [Fintype ι] [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The parameter cube, written as a ball in the supremum norm. -/
def timeCube (ι : Type*) [Fintype ι] := closedBall (0 : ι → ℝ) (1/4)

theorem duration_range {s : ℝ} (hs : 0 ≤ s) {z : ι → ℝ} (hz : z ∈ timeCube ι) (i : ι) :
    s * (1 + z i) ∈ Icc 0 (2 * s) := by
  have hn : ‖z‖ ≤ 1/4 := by simpa [timeCube, mem_closedBall] using hz
  have hi := (norm_le_pi_norm z i).trans hn
  rw [Real.norm_eq_abs] at hi
  obtain ⟨hl,hu⟩ := abs_le.mp hi
  exact ⟨mul_nonneg hs (by linarith only [hl]),
    (mul_le_mul_of_nonneg_left (show 1 + z i ≤ 2 by linarith only [hu]) hs).trans_eq
      (mul_comm s 2)⟩

/-- The flow is only needed from the smooth image inside one chart ball.
No value of F outside that initial set is constrained. In particular the
ambient extension need not have a unique geodesic flow. -/
structure ChartFlows (e : OpenPartialHomeomorph X E) (q : X) (V : Set X) (R C : ℝ)
    (Z : ι → E → E) (F : ι → X → ℝ → X) : Prop where
  init : ∀ i x, x ∈ V → x ∈ e.source → ‖e x - e q‖ < R → F i x 0 = x
  stay : ∀ i x, x ∈ V → x ∈ e.source → ‖e x - e q‖ < R → ∀ t ≥ 0, F i x t ∈ V
  cont : ∀ i, ContinuousOn (Function.uncurry (F i))
    ({x | x ∈ V ∧ x ∈ e.source ∧ ‖e x - e q‖ < R} ×ˢ Ici 0)
  paths : ∀ i x, x ∈ V → x ∈ e.source → ‖e x - e q‖ < R → ∃ v a,
    ChartTrajectory e (e q) R C (F i x) v a ∧ v 0 = Z i (e x)

namespace ChartFlows
variable {e : OpenPartialHomeomorph X E} {q x₀ : X} {V : Set X} {R C ε δ M s : ℝ}
  {Z : ι → E → E} {F : ι → X → ℝ → X}

/-- The sum of the prescribed initial displacements based at the candidate
exit. The estimate below bounds the error incurred by changing each
starting point to the actual previous endpoint. -/
def model (W : ι → E) (s : ℝ) (S : Finset ι) (z : ι → ℝ) :=
  ∑ i ∈ S, (s * (1 + z i)) • W i

theorem concatenate (h : ChartFlows e q V R C Z F)
    (hC : 0 ≤ C) (hR : closedBall (e q) R ⊆ e.target)
    (hM : 0 < M) (hs : 0 < s) (hδ : δ ≤ R) (hε : 0 < ε)
    (hW : ∀ i, ‖Z i (e q)‖ + 2 * ε < M)
    (hZ : ∀ y, ‖y - e q‖ < δ → ∀ i, ‖Z i y - Z i (e q)‖ ≤ ε)
    (h₀ : x₀ ∈ V) (hsrc : x₀ ∈ e.source)
    (hrange : ‖e x₀ - e q‖ + M * (2 * s) * ((Fintype.card ι : ℝ) + 1) < δ)
    (hacc : C * M ^ 2 * (2 * s) ≤ ε) (S : Finset ι) :
    ∃ p : (ι → ℝ) → X, ContinuousOn p (timeCube ι) ∧ ∀ z ∈ timeCube ι,
      p z ∈ V ∧ p z ∈ e.source ∧
      ‖e (p z) - e q‖ ≤ ‖e x₀ - e q‖ + M * (2 * s) * (S.card : ℝ) ∧
      ‖(e (p z) - model (fun i => Z i (e q)) s S z) - e x₀‖ ≤
        2 * ε * (2 * s) * (S.card : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => x₀, continuousOn_const, ?_⟩
    intro z _
    simp [h₀, hsrc, model]
  | @insert i S hi ih =>
    obtain ⟨p, hp, hgood⟩ := ih
    let t (z : ι → ℝ) := s * (1 + z i)
    let p' (z : ι → ℝ) := F i (p z) (t z)
    have ht : Continuous t := continuous_const.mul (continuous_const.add (continuous_apply i))
    have hr (z : ι → ℝ) (hz : z ∈ timeCube ι) :
        ‖e (p z) - e q‖ + M * (2 * s) < δ := by
      have hn : (S.card : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr S.card_le_univ
      have hc := mul_le_mul_of_nonneg_left hn (show 0 ≤ M * (2 * s) by positivity)
      linarith only [hc, hrange, (hgood z hz).2.2.1]
    have hr' (z : ι → ℝ) (hz : z ∈ timeCube ι) : ‖e (p z) - e q‖ < δ :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hr z hz)
    refine ⟨p', ?_, ?_⟩
    · apply (h.cont i).comp (hp.prodMk ht.continuousOn)
      intro z hz
      obtain ⟨hzv, hzs, _⟩ := hgood z hz
      exact ⟨⟨hzv, hzs, (hr' z hz).trans_le hδ⟩, (duration_range hs.le hz i).1⟩
    intro z hz
    obtain ⟨hzv, hzs, hzb, hze⟩ := hgood z hz
    have hzt : t z ∈ Icc 0 (2*s) := duration_range hs.le hz i
    have hzR := (hr' z hz).trans_le hδ
    obtain ⟨v, a, htraj, hv⟩ := h.paths i (p z) hzv hzs hzR
    have hf₀ := h.init i (p z) hzv hzs hzR
    have hb : ‖e (F i (p z) 0) - e q‖ + M * (2 * s) < R := by
      rw [hf₀]
      exact (hr z hz).trans_le hδ
    have hv' : ‖v 0 - Z i (e q)‖ ≤ ε := hv ▸ hZ _ (hr' z hz) i
    have hstep := htraj.local_expansion hC hM hR (hf₀.symm ▸ hzs) hb (hW i) hv' hacc hzt
    rw [hf₀] at hstep
    refine ⟨h.stay i (p z) hzv hzs hzR _ hzt.1, hstep.1, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      have hd : ‖e (p' z) - e (p z)‖ ≤ M * (2 * s) :=
        hstep.2.1.trans (mul_le_mul_of_nonneg_left hzt.2 hM.le)
      linarith only [norm_sub_le_norm_sub_add_norm_sub (e (p' z)) (e (p z)) (e q), hd, hzb]
    · rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      let D := model (fun j => Z j (e q)) s S z
      have hmodel : model (fun j => Z j (e q)) s (insert i S) z = t z • Z i (e q) + D :=
        Finset.sum_insert hi
      rw [hmodel]
      have he : e (p' z) - (t z • Z i (e q) + D) - e x₀ =
          (e (p' z) - t z • Z i (e q) - e (p z)) + (e (p z) - D - e x₀) := by abel
      rw [he]
      refine (norm_add_le _ _).trans ((add_le_add hstep.2.2 hze).trans ?_)
      linarith only [mul_le_mul_of_nonneg_left hzt.2 (show 0 ≤ 2 * ε by positivity)]
end ChartFlows
end Vacuum.Global
