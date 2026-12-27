module

public import Vacuum.Geometry.FixedTilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Converting the moving-tilt bulk measurement to the mixed norm
and estimating the two quadratic tilt terms used at the front. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
    {S K : Set Vec} {n : ℕ} {e B c : ℝ}

theorem StepBudget.tilt_mixed (h : StepBudget n M E f z S e B)
    (hr : Reached S c) (hc : 0 < c) :
    Attains S (tiltSize n f z) (c⁻¹*B^2) := by
  let G (x : Vec) := c⁻¹*tiltSize n f z x
  have hm := h.compact.measurableSet
  have hu : ContinuousOn G S := continuousOn_const.mul fun _ hx =>
    (h.tilted _ hx).continuous.continuousWithinAt
  have hn (x : Vec) : 0 ≤ G x := mul_nonneg (by positivity) (tiltSize_nonneg ..)
  have ha : (∫ x in S, G x) ≤ c⁻¹*B^2 := by
    unfold G
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.tilt (by positivity)
  apply Attains.mono _ ha
  refine ⟨_,hr.dominate hm (masked_measurable hm hu) (fun x _ => hn x)
    (hu.integrableOn_compact h.compact) ?_⟩
  intro r R hR t ht hm'
  rw [setIntegral_congr_fun (g:=fun _ => G (r.point t)) measurableSet_Icc
    (fun u hu => congrArg (c⁻¹*·) (steady_size
      (fun _ hv => h.tilt_reserve _ (hm' hv)) hu (Ioc_subset_Icc_self ht))),
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left (hc.le.trans hR.1),
    smul_eq_mul]
  unfold G
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (tiltSize_nonneg ..)
    (by rw [← div_eq_mul_inv]; exact (one_le_div hc).mpr hR.1)

def clockQuadratic (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  realTwice (conj (slope z x) * tiltC f z x) - slope z x * conj (slope z x)

def boostQuadratic (f : Vec → ℝ) (z : Slopes) (x : Vec) :=
  2 * (slope z x * conj (tiltBoost f z x))

theorem quadratic_terms (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {M E f z S e B}, S ⊆ K →
      StepBudget n M E f z S e B → B^2 ≤ η →
      ∀ᵐ x ∂volume.restrict S, sumSq n (clockQuadratic f z) x +
        sumSq n (boostQuadratic f z) x ≤ C * (B^2 * tiltSize n f z x) := by
  obtain ⟨η,hη,_,hδ⟩ := tilt_threshold n hc hk
  have h₁ := TiltSample.slope_fit n K
  have h₂ := TiltSample.c_fit n hc hk
  have h₃ := TiltSample.boost n hc hk
  obtain ⟨A,hA,ha⟩ :=
    (((h₁.cnj.product h₂).top.real_pair).sub (h₁.product h₁.cnj).top).bound
  obtain ⟨D,hD,hd⟩ := ((h₁.product h₃.cnj).top.scale 2).bound
  refine ⟨η,2*(A+D),hη,by positivity,?_⟩
  intro M E f z S e B hs h hb
  filter_upwards [ae_restrict_mem h.compact.measurableSet,h.low_tilt] with x hx hl
  have ht := h.tilted x hx
  let s : TiltSample n K := ⟨x,hs hx,f,z,ht.shift,ht.slope_reg,ht.positive,hl.trans h.small,
    hδ (hs hx) ht.shift (hl.trans hb)⟩
  refine (add_le_add (ha s) (hd s)).trans ?_
  rw [← add_mul,mul_assoc,← mul_assoc (2:ℝ),mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    change tiltSize (low n) f z x * tiltSize n f z x +
      tiltSize n f z x * tiltSize (low n) f z x ≤ _
    rw [mul_comm (tiltSize n f z x),← two_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
      (tiltSize_nonneg ..)) (by norm_num)) (add_nonneg hA hD)

end Vacuum.Geometry.Spin.Spherical.Round
