module

public import Vacuum.Geometry.OrdinaryAlgebra
import Mathlib.Tactic.Positivity

/-! From true conormal words to every ordinary jet off the shifted
front. Constants can depend on the closed tile, never on the index
of the smoothing sequence. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set Complex
open scoped Topology

variable {k : ℕ} {K : Set Vec} {f : ℕ → Scalar}

theorem ordinary_direction (i : Slot) (k : ℕ) (hc : IsCompact K)
    (hx : ∀ x ∈ K, x 0 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ f : Scalar, ContDiffAt ℝ (↑(k+1:ℕ)) f x →
      sumSq k (D (axis i) f) x ≤ C * sumSq (k+1) f x := by
  by_cases hi : i=0
  · subst i
    have hn (x : Vec) (h : x ∈ K) : U x ≠ 0 := ofReal_ne_zero.mpr (hx x h)
    have hr (x : Vec) (h : x ∈ K) : ContDiffAt ℝ k U⁻¹ x :=
      (U_reg _ _).inv (hn x h)
    obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f:=sumSq k U⁻¹)
      (fun x h => (sumSq_cont (hr x h)).continuousWithinAt)
    have hp := productConstant_nonneg k
    refine ⟨productConstant k * (|A| * (bundle k).card),by positivity,?_⟩
    intro x h g hg
    have he : D (axis 0) g =ᶠ[𝓝 x] fun y => (U y)⁻¹ * du 0 g y := by
      filter_upwards [(U_reg x 1).continuousAt.eventually_ne (hn x h)] with y hy
      rw [← normal_u,inv_mul_cancel_left₀ hy]
      rfl
    have ha : sumSq k U⁻¹ x ≤ |A| :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hA _ h).trans (le_abs_self _))
    rw [sumSq_congr he,mul_assoc,mul_assoc]
    exact (sumSq_rough (hr _ h) (du_reg hg 0)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ha (sumSq_direction _ _ _ _) (sumSq_nonneg ..) (abs_nonneg A)) hp)
  refine ⟨(bundle k).card,by positivity,fun x _ g _ => ?_⟩
  rw [show D (axis i) g = du i g by funext; simp [du,conormal,hi]]
  exact sumSq_direction ..

theorem ordinary_of_sumSq (L : ℂ →L[ℝ] ℝ) (hc : IsCompact K)
    (hx : ∀ x ∈ K, x 0 ≠ 0)
    (hr : ∀ᶠ j in atTop, ∀ x ∈ K, ContDiffAt ℝ k (f j) x)
    (hb : ∃ A : ℝ, ∀ᶠ j in atTop, ∀ x ∈ K, sumSq k (f j) x ≤ A) :
    Ordinary k (fun j => L ∘ f j) K := by
  induction k generalizing f <;> apply Ordinary.assemble
  all_goals try
    filter_upwards [hr] with j hj x h
    exact L.contDiff.contDiffAt.comp _ (hj _ h)
  all_goals try
    obtain ⟨A,hA⟩ := hb
    refine ⟨‖L‖*Real.sqrt A,by positivity,?_⟩
    filter_upwards [hr,hA] with j hj ha x h
    exact bounded_jet L (hj _ h) (w:=[]) (by simp) (by simp) (ha _ h)
  · intro m hm; omega
  case succ.hd k ih =>
    rintro m hm i
    obtain rfl : m = k := by omega
    obtain ⟨C,hC,he⟩ := ordinary_direction i m hc hx
    obtain ⟨A,hA⟩ := hb
    have hh : Ordinary m (fun j => L ∘ D (axis i) (f j)) K := by
      apply ih
      · filter_upwards [hr] with j hj x h
        exact D_regular _ (hj _ h) (by simp)
      refine ⟨C*A,?_⟩
      filter_upwards [hr,hA] with j hj ha x h
      exact (he _ h _ (hj _ h)).trans (mul_le_mul_of_nonneg_left (ha _ h) hC)
    apply hh.congr
    filter_upwards [hr] with j hj x h
    filter_upwards [(hj _ h).eventually (Inputs.finite _)] with y hy
    exact DFunLike.congr_fun
      (L.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv _

end Vacuum.Geometry.Spin.Spherical.Calc
