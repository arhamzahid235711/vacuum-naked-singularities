module

public import Vacuum.Global.RegularStrip
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The affine optical gradient and the paired cut normal

In adapted coordinates the incoming generator K is constant and
g(K,·) = −2 dv on a germ. Symmetry of the optical Hessian and
metric compatibility prove Γ(K,K)=0. At a stationary point of the
cut clock the actual paired normal is K divided by dv(L).
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem mink_causal_le {x y : R4} (hx : mink x x ≤ 0) (hy : mink y y ≤ 0)
    (hxt : 0 < x 0) (hyt : 0 < y 0) : mink x y ≤ 0 := by
  have hsq : 0 ≤ x 0 ^ 2 * mink y y + y 0 ^ 2 * mink x x - 2 * x 0 * y 0 * mink x y := by
    unfold mink
    convert (add_nonneg (add_nonneg (sq_nonneg (x 0 * y 1 - y 0 * x 1))
      (sq_nonneg (x 0 * y 2 - y 0 * x 2))) (sq_nonneg (x 0 * y 3 - y 0 * x 3))) using 1
    ring
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2 * x 0 * y 0 by positivity)
  linarith only [hsq,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (y 0)) hx,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x 0)) hy]

theorem Lorentzian.null_pair_le {g : Bilinear4} {T u v : R4} (hg : Lorentzian g)
    (hT : g T T < 0) (hu : FutureNull g T u) (hv : FutureNull g T v) :
    g u v ≤ 0 := by
  obtain ⟨A,k,hk,h₀,hA⟩ := hg.adapt hT
  obtain ⟨x,rfl⟩ := A.surjective u
  obtain ⟨y,rfl⟩ := A.surjective v
  obtain ⟨hxx,hx⟩ := hu
  obtain ⟨hyy,hy⟩ := hv
  rw [← h₀,hA,mink_time_left] at hx hy
  rw [hA] at hxx hyy ⊢
  exact mul_nonpos_of_nonneg_of_nonpos hk.le (mink_causal_le
    (nonpos_of_mul_nonpos_right hxx.le hk) (nonpos_of_mul_nonpos_right hyy.le hk)
    (neg_neg_iff_pos.mp (neg_of_mul_neg_right hx hk.le))
    (neg_neg_iff_pos.mp (neg_of_mul_neg_right hy hk.le)))

theorem Lorentzian.future_null_of_pair {g : Bilinear4} {T u v : R4} (hg : Lorentzian g)
    (hT : g T T < 0) (hu : FutureNull g T u) (hv : g v v = 0) (h : g u v < 0) :
    FutureNull g T v := by
  have hn : v ≠ 0 := by intro hz; rw [hz,map_zero] at h; exact lt_irrefl _ h
  have hs := hg.null_pair_ne hT hv hn
  refine ⟨hv,?_⟩
  rcases lt_or_gt_of_ne hs with h'|h'
  · exact h'
  have hn' : FutureNull g T (-v) := ⟨by simp [hv],by rw [map_neg]; exact neg_lt_zero.mpr h'⟩
  have hc := hg.null_pair_le hT hu hn'
  rw [map_neg] at hc
  exact (h.not_ge (neg_nonpos.mp hc)).elim

structure OpticalAt (D : CoordinateData) (v : R4 → ℝ) (K x : R4) : Prop where
  levi : D.LeviAt x
  regular : ContDiffAt ℝ 2 v x
  gradient : ∀ᶠ z in 𝓝 x, ∀ w, D.g z K w = -2 * fderiv ℝ v z w
  null : ∀ᶠ z in 𝓝 x, D.g z K K = 0

namespace OpticalAt
variable {D : CoordinateData} {v : R4 → ℝ} {K x : R4}
  (h : OpticalAt D v K x)
include h

theorem gradient_deriv (u w : R4) :
    fderiv ℝ D.g x u K w = -2 * fderiv ℝ (fderiv ℝ v) x u w := by
  have hL := (h.levi.deriv.hasFDerivAt.clm_apply
    (hasFDerivAt_const K x)).clm_apply (hasFDerivAt_const w x)
  have hdv := (h.regular.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hR := (hdv.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).const_mul (-2)
  have he := hL.unique (hR.congr_of_eventuallyEq (h.gradient.mono fun _ hy => hy w))
  simpa using congrArg (fun f : R4 →L[ℝ] ℝ => f u) he

theorem null_deriv (u : R4) : fderiv ℝ D.g x u K K = 0 := by
  have hL := (h.levi.deriv.hasFDerivAt.clm_apply
    (hasFDerivAt_const K x)).clm_apply (hasFDerivAt_const K x)
  have hR := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  have he := hL.unique (hR.congr_of_eventuallyEq h.null)
  simpa using congrArg (fun f : R4 →L[ℝ] ℝ => f u) he

/-- Constant coordinate direction of an optical gradient is affine,
even when v itself is a nonlinear clock in the chosen chart. -/
theorem affine : D.Γ x K K = 0 := by
  apply h.levi.signature.nondegenerate
  intro w
  have h₀ := h.null_deriv w
  have h₁ := h₀
  rw [h.gradient_deriv, (h.regular.isSymmSndFDerivAt (by simp)).eq w K,
    ← h.gradient_deriv,h.levi.compat] at h₀
  rw [h.levi.compat,h.levi.signature.symm (D.Γ x w K),h.levi.symm w K] at h₁
  linarith

theorem normalized (s : NullScreen (D.g x) (D.T x))
    (hL : 0 < fderiv ℝ v x s.L) (h₁ : fderiv ℝ v x s.e₁ = 0)
    (h₂ : fderiv ℝ v x s.e₂ = 0) :
    s.normal = (fderiv ℝ v x s.L)⁻¹ • K := by
  symm
  apply s.is_normal.unique
  have hp : D.g x s.L ((fderiv ℝ v x s.L)⁻¹ • K) = -2 := by
    rw [map_smul,smul_eq_mul,s.signature.symm s.L K,h.gradient.self_of_nhds]
    field_simp
  have hn : D.g x ((fderiv ℝ v x s.L)⁻¹ • K) ((fderiv ℝ v x s.L)⁻¹ • K) = 0 := by
    simp [h.null.self_of_nhds]
  refine ⟨s.signature.future_null_of_pair s.orientation s.outgoing hn (hp.trans_lt (by norm_num)),
    hp,?_,?_⟩
  · rw [map_smul,s.signature.symm s.e₁ K,h.gradient.self_of_nhds,h₁]
    simp
  rw [map_smul,s.signature.symm s.e₂ K,h.gradient.self_of_nhds,h₂]
  simp

end OpticalAt
end Vacuum.Global
