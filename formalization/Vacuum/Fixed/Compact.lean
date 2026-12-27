module

public import Vacuum.Fixed.Spectrum
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Rellich compactness for the two balls of GC-027e

A bounded sequence converging at each degree converges one order
lower. Conversely, convergence one order lower determines the limit
of every coefficient. We also keep the bound at the original order.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric Set
open scoped ENNReal
namespace Vacuum.Fixed

theorem coeff_norm_sq (x : Coeff) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem summable_majorant (c : ℝ) :
    Summable (fun i : ℕ ↦ (c / ((i : ℝ) + 1)) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  simpa only [Nat.cast_add, Nat.cast_one, div_pow, ← mul_div_assoc, mul_one] using
    h.mul_left (c ^ 2)

private theorem lower_majorant {x : Coeff} {c : ℝ} (hx : ‖x‖ ≤ c)
    (i j : ℕ) : ‖‖lower j x i‖ ^ 2‖ ≤ (c / ((i : ℝ) + 1)) ^ 2 := by
  have hc := (norm_nonneg _).trans hx
  have h : (i : ℝ) + 1 ≤ freq (i+j) :=
    le_trans (by simp) (one_add_le_freq (i+j))
  rw [Real.norm_of_nonneg (sq_nonneg _), lower_apply, norm_mul, norm_inv,
    Real.norm_of_nonneg (freq_pos _).le, inv_mul_eq_div]
  have hf := freq_pos (i+j)
  gcongr
  exact (norm_coord x i).trans hx

variable {ι : Type*} {l : Filter ι} {f : ι → Coeff} {y z : Coeff} {r : ℝ}

/-- Convergence in a bounded ball improves to norm convergence one
order lower. No summable majorant for the high coefficients is used. -/
theorem lower_tendsto (j : ℕ) (hb : ∀ᶠ n in l, ‖f n‖ ≤ r)
    (hc : ∀ i, Tendsto (fun n ↦ f n i) l (𝓝 (y i))) :
    Tendsto (fun n ↦ lower j (f n)) l (𝓝 (lower j y)) := by
  let g (n : ι) (i : ℕ) := ‖lower j (f n - y) i‖ ^ 2
  have h : Tendsto (fun n ↦ ∑' i, g n i) l (𝓝 (∑' _i : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_majorant (r + ‖y‖)) ?_ ?_
    · intro i
      have ht := (((hc i).sub_const (y i)).const_mul (freq (i+j))⁻¹).norm.pow 2
      change Tendsto (fun x ↦ ‖(freq (i+j))⁻¹ * (f x i - y i)‖ ^ 2) l (𝓝 0)
      simpa only [sub_self, mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] using ht
    · exact hb.mono fun n hn i ↦ lower_majorant (norm_sub_le_of_le hn le_rfl) i j
  simp only [tsum_zero, g, ← coeff_norm_sq, map_sub] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

theorem coord_of_lower_tendsto {j : ℕ}
    (h : Tendsto (fun n ↦ lower j (f n)) l (𝓝 (lower j y))) (i : ℕ) :
    Tendsto (fun n ↦ f n i) l (𝓝 (y i)) := by
  have H := ((cont_coord i).continuousAt.tendsto.comp h).const_mul (freq (i+j))
  simpa only [Function.comp_apply, lower_apply, ← mul_assoc, mul_inv_cancel₀ (freq_pos _).ne',
    one_mul] using H

/-- Weak sequential compactness in coordinates with no loss in the
radius or change of centre. -/
theorem ball_subseq {x : ℕ → Coeff} (hx : ∀ n, x n ∈ closedBall z r) :
    ∃ y ∈ closedBall z r, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i, Tendsto (fun n ↦ x (σ n) i) atTop (𝓝 (y i)) := by
  have hbx : Bornology.IsBounded (range x) :=
    isBounded_closedBall.subset (range_subset_iff.mpr hx)
  obtain ⟨b, hb⟩ := hbx.exists_norm_le
  have h : ∀ n, (fun i ↦ x n i) ∈ univ.pi (fun _ ↦ closedBall (0 : ℝ) b) := by
    intro n i _
    rw [mem_closedBall, dist_zero_right]
    exact (norm_coord (x n) i).trans (hb _ (mem_range_self _))
  obtain ⟨v, -, σ, hs, hv⟩ := (isCompact_univ_pi
    (fun _ ↦ isCompact_closedBall _ _)).tendsto_subseq h
  have hbs : Bornology.IsBounded (range (x ∘ σ)) :=
    hbx.subset (range_comp_subset_range _ _)
  let y : Coeff := ⟨v, lp.memℓp_of_tendsto hbs hv⟩
  refine ⟨y, ?_, σ, hs, fun i ↦ hv.apply_nhds i⟩
  rw [mem_closedBall, dist_eq_norm]
  apply lp.norm_le_of_tendsto (F := fun n ↦ x (σ n) - z) (l := atTop)
  · exact Eventually.of_forall fun n ↦ by
      simpa only [mem_closedBall, dist_eq_norm] using hx (σ n)
  · exact tendsto_pi_nhds.mpr fun i ↦ (hv.apply_nhds i).sub_const (z i)

/-- A ball at the higher order viewed in the lower norm. -/
def compactBall (j : ℕ) (z : Coeff) (r : ℝ) : Set Coeff :=
  lower j '' closedBall z r

theorem compactBall_convex (j : ℕ) (z : Coeff) (r : ℝ) :
    Convex ℝ (compactBall j z r) :=
  (convex_closedBall z r).linear_image (lower j).toLinearMap

theorem compactBall_nonempty (j : ℕ) (z : Coeff) (hr : 0 ≤ r) :
    (compactBall j z r).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_closedBall_self hr)⟩

theorem compactBall_isCompact (j : ℕ) (z : Coeff) (r : ℝ) :
    IsCompact (compactBall j z r) := by
  apply IsSeqCompact.isCompact
  intro x hx
  choose v hv he using hx
  obtain ⟨y, hy, σ, hs, hc⟩ := ball_subseq hv
  refine ⟨_, mem_image_of_mem _ hy, σ, hs, ?_⟩
  have hb : ∀ n, ‖v (σ n)‖ ≤ r + ‖z‖ := by
    intro n
    rw [← dist_zero_right (v (σ n)), ← dist_zero_right z]
    exact (dist_triangle _ z _).trans (add_le_add_left (mem_closedBall.mp (hv (σ n))) _)
  simpa only [Function.comp_def, he] using
    lower_tendsto (f := v ∘ σ) (y := y) j (Eventually.of_forall hb) hc

end Vacuum.Fixed
