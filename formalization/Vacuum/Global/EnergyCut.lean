module

public import Vacuum.Global.EnergyBox

/-!
# C¹ localization by the square of the positive part

The localization width can be chosen small after fixing the divergence
constant. Thus the negative cutoff derivative dominates the divergence
term without an extra exponential factor.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

def cut (t : ℝ) := (max t 0)^2

theorem cut_derivative (t : ℝ) : HasDerivAt cut (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le,mul_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds ht] with x hx
    simp [cut,max_eq_right hx.le]
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
      exact (by simpa using hc.tendsto 0 :
        Tendsto (fun t : ℝ => max t 0) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    apply h.congr'
    filter_upwards with t
    rcases le_or_gt t 0 with ht | ht
    · simp [cut,max_eq_right ht]
    · simp only [cut,zero_add,max_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,
        max_eq_left ht.le,smul_eq_mul]
      field_simp
  · rw [max_eq_left ht.le]
    have h : HasDerivAt (fun y : ℝ => y^2) (2*t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with x hx
    simp [cut,max_eq_left hx.le]

theorem cut_c1 : ContDiff ℝ 1 cut := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (cut_derivative t).differentiableAt,?_⟩
  rw [show deriv cut = fun x => 2 * max x 0 from funext fun x => (cut_derivative x).deriv]
  fun_prop

variable {P : Vec → Vec} {L : Vec → ℝ} {p : Vec}

theorem D_cut (h : ContDiffAt ℝ 1 L p) (v : Vec) :
    D v (cut ∘ L) p = D v L p * (2 * max (L p) 0) := by
  rw [D_comp _ (cut_derivative (L p)).differentiableAt (h.differentiableAt one_ne_zero)]
  unfold D
  rw [(cut_derivative _).hasFDerivAt.fderiv]
  rfl

def weighted (L : Vec → ℝ) (P : Vec → Vec) (x : Vec) : Vec := cut (L x) • P x

theorem weighted_c1 (h : ContDiffAt ℝ 1 L p) (hp : ContDiffAt ℝ 1 P p) :
    ContDiffAt ℝ 1 (weighted L P) p := (cut_c1.contDiffAt.comp p h).smul hp

theorem weighted_div (h : ContDiffAt ℝ 1 L p) (hp : ContDiffAt ℝ 1 P p) :
    divergence (weighted L P) p =
      (max (L p) 0)^2 * divergence P p + D (P p) L p * (2 * max (L p) 0) := by
  have he := divergence_smul (cut_c1.contDiffAt.comp p h) hp
  rw [D_cut h] at he
  exact he

theorem weighted_sign {c C e : ℝ} (hc : 0 < c) (he : 0 ≤ e)
    (h : ContDiffAt ℝ 1 L p) (hp : ContDiffAt ℝ 1 P p)
    (hd : divergence P p ≤ C * e) (hs : D (P p) L p ≤ -c * e)
    (hw : C * L p ≤ c) :
    divergence (weighted L P) p ≤ 0 ∧ (0 < L p → divergence (weighted L P) p = 0 → e = 0) := by
  rw [weighted_div h hp]
  rcases le_or_gt (L p) 0 with hl | hl
  · simp [max_eq_right hl,hl.not_gt]
  rw [max_eq_left hl.le]
  have hd' := mul_le_mul_of_nonneg_left hd (sq_nonneg (L p))
  have hs' := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2 * L p)
  have hw' := mul_le_mul_of_nonneg_right hw (mul_nonneg hl.le he)
  have hh : L p ^ 2 * divergence P p + D (P p) L p * (2 * L p) ≤ -(c * L p * e) := by
    linarith only [hd',hs',hw']
  refine ⟨hh.trans (neg_nonpos.mpr (by positivity)),fun _ hz => ?_⟩
  by_contra hn
  have h₀ := mul_pos (mul_pos hc hl) (lt_of_le_of_ne he (Ne.symm hn))
  linarith only [hh,hz,h₀]

end Vacuum.Global.Restart
