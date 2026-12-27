module

public import Vacuum.Fixed.Hardy
import Mathlib.Tactic.Linarith

/-!
# Compact scalar representatives in the closed meridian

The limit has the original upper bound, although point evaluation
is passed to the limit in the lower order.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Fixed.Zonal.Change

variable {m : ℕ} {f : ℝ → ℝ} {a : ℝ}

theorem scalar_subseq {F : ℕ → ℝ → ℝ} (hm : 4 ≤ m) (h : ∀ n, Estimate m (F n) a) :
    ∃ f, Estimate m f a ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ t ∈ heights, Tendsto (fun n => F (σ n) t) atTop (𝓝 (f t)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  choose x hx hb using fun i => (h i).coeff
  have hc (n) : lower 0 (x n) ∈ compactBall 0 0 a :=
    mem_image_of_mem _ (by simpa [mem_closedBall] using hb n)
  obtain ⟨_,⟨v,hv,rfl⟩,σ,hs,ht⟩ := (compactBall_isCompact 0 0 a).tendsto_subseq hc
  have hm' : 3 ≤ m+1 := by omega
  refine ⟨series (m+1) 0 v,⟨series_cont hm' _,series_invariant _ _,v,series_represents hm' _,
    by simpa [mem_closedBall] using hv⟩,σ,hs,?_⟩
  intro t hw
  have hp : Continuous (fun y => series m 0 y t) :=
    continuousOn_univ.mp
      (series_joint (by omega) continuousOn_id continuousOn_const (fun _ _ => hw))
  rw [series_lower]
  apply ((hp.tendsto _).comp ht).congr'
  apply Eventually.of_forall
  intro n
  change series m 0 (lower 0 (x (σ n))) t = F (σ n) t
  rw [← series_lower]
  exact ((hx _).recover hm' (h _).cont (h _).invariant hw).symm

theorem mode_tendsto (hm : 3 ≤ m) (h : Estimate m f a) {t} (ht : t ∈ heights) :
    Tendsto (fun n => sumModes f (Finset.range n) t) atTop (𝓝 (f t)) :=
  ((mode_approx hm h).limit.tendsto_at ht).comp tendsto_finset_range

theorem mode_deriv_tendsto (hm : 5 ≤ m) (h : Estimate m f a) {t} (ht : t ∈ strip) :
    Tendsto (fun n => deriv (sumModes f (Finset.range n)) t) atTop (𝓝 (deriv f t)) := by
  obtain ⟨x,hx,_⟩ := h.coeff
  have hd (s : Finset ℕ) : deriv (sumModes f s) t = partialSeries m 1 x s t := by
    rw [mode_series hx]
    exact (HasDerivAt.fun_sum (A := fun i => term m 0 x i) (A' := fun i => term m 1 x i t)
      (u := s) (fun _ _ => (dmode_derivative _ 0 t).const_mul _)).deriv
  simp_rw [hd,(hx.derivative hm h.cont h.invariant t ht).deriv]
  exact ((approx_series hm x).limit.tendsto_at (Ioo_subset_Icc_self ht)).comp tendsto_finset_range

end Vacuum.Fixed.Zonal.Change
