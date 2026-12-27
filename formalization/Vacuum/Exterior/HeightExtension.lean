module

public import Vacuum.Exterior.PoleRepresentation

/-!
One-sided height derivatives from actual Cartesian diameter data
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

open Real Diameter Diameter.OddAxis

def diameter (r : ℝ) : Label := ![r,0]
def atRadius (s r : ℝ) := lat s (diameter r)

theorem polar_nonneg {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ polarSquare x := by
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)

theorem polar_pos {x : ℝ} (hx : |x| < 1) : 0 < polarSquare x := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

theorem radius_at {s x : ℝ} (hs : s^2 = 1) (hx : |x| < 1) :
    atRadius s (√(polarSquare (s*x))) = x := by
  have hh : |s*x| < 1 := by rw [abs_mul,abs_sign hs,one_mul];exact hx
  have hu := polar_pos hh
  have hw : 1+s*x > 0 := by linarith [(abs_lt.mp hh).1]
  have he : 4/(4+polarSquare (s*x)) = (1+s*x)/2 := by
    apply (div_eq_iff (show 4 + polarSquare (s*x) ≠ 0 by positivity)).mpr
    unfold polarSquare
    field_simp
    ring
  simp [atRadius,lat,diameter,w,r2,sq_sqrt hu.le,he]
  linear_combination x*hs

variable {f : ℝ → ℝ} {s : ℝ}

def liftHeight (s : ℝ) (f : ℝ → ℝ) := quotientHeight f ∘ fun x => polarSquare (s*x)

theorem lift_regular (hs : s^2 = 1) (h : OddAxis f) {x : ℝ}
    (hx : x ∈ Icc (-1:ℝ) 1) (hn : 1+s*x ≠ 0) :
    ContDiffWithinAt ℝ 1 (liftHeight s f) (Icc (-1) 1) x := by
  have hm : MapsTo (fun u => polarSquare (s*u)) (Icc (-1:ℝ) 1) (Ici 0) := by
    intro y hy
    apply polar_nonneg
    rw [abs_mul,abs_sign hs,one_mul]
    exact abs_le.mpr hy
  have hc : ContDiffAt ℝ 1 (fun u => polarSquare (s*u)) x := by
    unfold polarSquare
    fun_prop (disch := exact hn)
  exact (h.regular _ (hm hx)).comp x (f := fun u => polarSquare (s*u)) hc.contDiffWithinAt hm

theorem lift_eq (hs : s^2 = 1) {g : ℝ → ℝ}
    (h : ∀ r, r ≠ 0 → f r = g (atRadius s r) * r) {x : ℝ} (hx : |x| < 1) :
    liftHeight s f x = g x := by
  have hu := polar_pos (show |s*x| < 1 by rw [abs_mul,abs_sign hs,one_mul];exact hx)
  have ht := (sqrt_pos_of_pos hu).ne'
  rw [liftHeight,Function.comp_apply,quotientHeight,ite_eq_right hu.ne',h _ ht,radius_at hs hx,
    mul_div_cancel_right₀ _ ht]


theorem diameter_regular {g : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (h : ∀ r, r ≠ 0 → f r = g (atRadius s r) * r) : OddAxis f := by
  have hh (r : ℝ) (hr : r ≠ 0) : f (-r) = -f r := by
    rw [h _ (neg_ne_zero.mpr hr),h _ hr,
      show atRadius s (-r) = atRadius s r by simp [atRadius,lat,diameter,w,r2],mul_neg]
  refine ⟨hf,fun r => ?_⟩
  by_cases hr : r = 0
  · subst r
    have hc : Tendsto (fun t => f (-t)) (𝓝[≠] 0) (𝓝 (f (-0))) :=
      (hf.continuous.comp continuous_neg).continuousWithinAt
    have hd : Tendsto (fun t => -f t) (𝓝[≠] 0) (𝓝 (-f 0)) :=
      hf.continuous.neg.continuousWithinAt
    apply tendsto_nhds_unique_of_eventuallyEq hc hd
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hh t ht
  exact hh _ hr

/-- Both endpoint values and derivatives are determined by the Cartesian
fields. No differentiability is required of g at its assigned pole values. -/
theorem extend {k g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hk : ContDiff ℝ 3 k)
    (hu : ∀ r, r ≠ 0 → f r = g (atRadius 1 r)*r)
    (hv : ∀ r, r ≠ 0 → k r = g (atRadius (-1) r)*r) :
    ∃ G : ℝ → ℝ, ContDiffOn ℝ 1 G (Icc (-1:ℝ) 1) ∧ EqOn G g (Ioo (-1) 1) := by
  let G (x : ℝ) := if x = -1 then liftHeight (-1) k x else liftHeight 1 f x
  have ha (x : ℝ) (hx : x ≠ -1) : G x = liftHeight 1 f x := ite_eq_right hx
  have he : EqOn G g (Ioo (-1:ℝ) 1) := fun x hx =>
    (ha _ hx.1.ne').trans (lift_eq (by norm_num) hu (abs_lt.mpr hx))
  refine ⟨G,fun x hx => ?_,he⟩
  rcases eq_or_ne x (-1) with h|h
  · subst x
    apply (lift_regular (s := -1) (by norm_num) (diameter_regular hk hv) hx (by norm_num)
      ).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (-1:ℝ)<1))] with y hy hy'
      rcases hy.1.eq_or_lt with hh|hh
      · subst y; simp [G]
      exact (he (show y ∈ _ from ⟨hh,hy'⟩)).trans
        (lift_eq (by norm_num) hv (abs_lt.mpr ⟨hh,hy'⟩)).symm
    simp [G]
  apply (lift_regular (s := 1) (by norm_num) (diameter_regular hf hu) hx
    (by intro hh;apply h;linarith)).congr_of_eventuallyEq _ (ha x h)
  exact ((eventually_ne_nhds h).mono ha).filter_mono nhdsWithin_le_nhds

end Latitude
end Vacuum.Exterior
