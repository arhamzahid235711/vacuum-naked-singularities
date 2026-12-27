module

public import Vacuum.Fixed.CutEstimate
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct detection on the meridian, without a spectral hypothesis

A smooth even displacement d has p = d' vanishing at the equator.
The divided difference p/t is therefore regular there. A flux with
zero endpoint values has a nonpositive derivative controlled by −d²
whenever the expansions agree. This is a one-dimensional proof of
the coercivity needed for (12).
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Fixed.Meridian

def flux (d p : ℝ → ℝ) (t : ℝ) : ℝ :=
  112 * (R t * (1 - 3*t^2) * p t * dslope p 0 t) + 544 * (d t * R t * p t)

def rate (t d p p₁ : ℝ) : ℝ :=
  let w := lap t p p₁
  49 * (4*(w+2*d)^2 - (d^2 + R t*p^2 + w^2)) -
    15*(d^2 + w^2) - 79*R t*p^2 -
    112*(R t)^2*(p₁ - p/t)^2 - 20*(w+6*d)^2

variable {d p p₁ : ℝ → ℝ} {t : ℝ}

private theorem slope_deriv (hp : HasDerivAt p (p₁ t) t) (h₀ : p 0 = 0) (ht : t ≠ 0) :
    HasDerivAt (dslope p 0) ((p₁ t * t - p t)/t^2) t := by
  have h : HasDerivAt (fun x ↦ p x/x) ((p₁ t * t - p t)/t^2) t := by
    simpa only [mul_one] using! hp.div (hasDerivAt_id' t) ht
  apply h.congr_of_eventuallyEq
  filter_upwards [dslope_eventuallyEq_slope_of_ne p ht] with x hx
  rw [hx, slope_def_field, h₀, sub_zero, sub_zero]

/-- The divergence identity with all square terms retained. -/
theorem flux_deriv (hd : HasDerivAt d (p t) t) (hp : HasDerivAt p (p₁ t) t)
    (h₀ : p 0 = 0) (ht : t ≠ 0) :
    HasDerivAt (flux d p) (rate t (d t) (p t) (p₁ t)) t := by
  have ha := (((hasDerivAt_id' t).fun_pow 2).const_mul 3).const_sub 1
  have h₁ := ((((radius_deriv t).fun_mul ha).fun_mul hp).fun_mul
    (slope_deriv hp h₀ ht)).const_mul 112
  have h₂ := ((hd.fun_mul (radius_deriv t)).fun_mul hp).const_mul 544
  unfold flux
  convert h₁.fun_add h₂ using 1
  rw [dslope_of_ne p ht, slope_def_field, h₀, sub_zero, sub_zero]
  unfold rate lap R
  norm_num
  field_simp
  ring

theorem flux_continuous (hd : ContinuousOn d (Icc 0 1)) (hp : ContinuousOn p (Icc 0 1))
    (hp₀ : DifferentiableAt ℝ p 0) : ContinuousOn (flux d p) (Icc 0 1) := by
  have hs : ContinuousOn (dslope p 0) (Icc 0 1) := by
    intro x hx
    by_cases h : x = 0
    · subst x
      exact (continuousAt_dslope_same.mpr hp₀).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne h).mpr (hp x hx)
  have hR : ContinuousOn R (Icc 0 1) :=
    fun x _ ↦ (radius_deriv x).continuousAt.continuousWithinAt
  unfold flux
  fun_prop

/-- The differentiated expansion equation gives a bound on a
primitive on a half-meridian. Only p(0)=0 is used at the equator. -/
theorem detect_half (hd : ContinuousOn d (Icc 0 1)) (hp : ContinuousOn p (Icc 0 1))
    (hp₀ : DifferentiableAt ℝ p 0) (h₀ : p 0 = 0)
    (hd' : ∀ x ∈ Ioo 0 1, HasDerivAt d (p x) x)
    (hp' : ∀ x ∈ Ioo 0 1, HasDerivAt p (p₁ x) x)
    (he : ∀ x ∈ Ioo 0 1,
      4*(lap x (p x) (p₁ x) + 2*d x)^2 ≤ (d x)^2 + R x*(p x)^2 + (lap x (p x) (p₁ x))^2) :
    ∀ x ∈ Icc (0:ℝ) 1, d x = 0 := by
  let f := flux d p
  let w (x : ℝ) := rate x (d x) (p x) (p₁ x)
  have hf (x) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (w x) x :=
    flux_deriv (hd' x hx) (hp' x hx) h₀ hx.1.ne'
  have hsign (x) (hx : x ∈ Ioo (0:ℝ) 1) : w x ≤ -15*(d x)^2 := by
    have hR : 0 ≤ R x := radius_nonneg (by rw [abs_of_pos hx.1]; exact hx.2.le)
    unfold w rate
    dsimp only
    linarith [he x hx, sq_nonneg (lap x (p x) (p₁ x)),
      mul_nonneg hR (sq_nonneg (p x)),
      mul_nonneg (sq_nonneg (R x)) (sq_nonneg (p₁ x-p x/x)),
      sq_nonneg (lap x (p x) (p₁ x) + 6*d x)]
  have hm : AntitoneOn f (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := w) (convex_Icc _ _)
      (flux_continuous hd hp hp₀)
    · rw [interior_Icc]
      exact fun x hx ↦ (hf x hx).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx ↦ (hsign x hx).trans (by nlinarith [sq_nonneg (d x)])
  have hf₀ : f 0 = 0 := by simp [f, flux, h₀]
  have hf₁ : f 1 = 0 := by simp [f, flux, R]
  have hz (x) (hx : x ∈ Icc (0:ℝ) 1) : f x = 0 :=
    le_antisymm ((hm (left_mem_Icc.mpr zero_le_one) hx hx.1).trans_eq hf₀)
      (hf₁.symm.trans_le (hm hx (right_mem_Icc.mpr zero_le_one) hx.2))
  have hi : Ioo (0:ℝ) 1 ⊆ {x ∈ Icc 0 1 | d x = 0} := by
    intro x hx
    refine ⟨Ioo_subset_Icc_self hx, ?_⟩
    have hconst : HasDerivAt f 0 x :=
      (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hz)
    have hw : w x = 0 := (hf x hx).unique hconst
    nlinarith [hsign x hx]
  have hc := closure_minimal hi (isClosed_Icc.isClosed_eq hd continuousOn_const)
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hc
  exact fun _ hx ↦ (hc hx).2

end Vacuum.Fixed.Meridian
