module

public import Vacuum.Exterior.SphereFlow

/-!
Uniform first variation along complete forward trajectories
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior

namespace Rotation
open Axial Forward Geometry
open InnerProductSpace

variable {J : ℝ → Jet} {δ z : ℝ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : ℝ × X → Space}

/-- Joint regularity in squared time gives exactly the right continuity
at the initial face used when exhausting the open time interval. -/
theorem initial_variation (h : ContDiff ℝ 1 (fun w : ℝ × X => F (w.1^2,w.2)))
    (x v : X) :
    Tendsto (variation F x v) (𝓝[>] 0) (𝓝 (variation F x v 0)) := by
  let Q := fun w : ℝ × X => F (w.1^2,w.2)
  have hc : Continuous (fun t : ℝ => fderiv ℝ Q (√t,x) (0,v)) :=
    ((h.continuous_fderiv one_ne_zero).comp (continuous_id.sqrt.prodMk continuous_const)).clm_apply
      continuous_const
  have he (t : ℝ) (ht : 0 ≤ t) : variation F x v t = fderiv ℝ Q (√t,x) (0,v) := by
    rw [← variation_eq _ _ (h.differentiable one_ne_zero (√t,x)),variation,variation]
    simp [Real.sq_sqrt ht]
  rw [he 0 le_rfl]
  refine (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (he t (le_of_lt ht)).symm

theorem length_zero (v : Space) : Axial.length 0 v = ‖v‖ := by
  simp [Axial.length]

def controls (F : ℝ × X → Space) (δ C : ℝ) :=
  ∀ x v t, 0 ≤ t → ‖variation F x v t‖ ≤ C * Real.exp (4*δ*t) * ‖variation F x v 0‖


theorem distortion (hp : Profile J δ z) :
    ∃ C, 1 ≤ C ∧ ∀ F : ℝ × X → Space,
    ContDiff ℝ 1 (fun w : ℝ × X => F (w.1^2,w.2)) →
    (∀ s, 0 < s → ∀ y, ContDiffAt ℝ 2 F (s,y)) →
    (∀ s, 0 < s → ∀ y, HasDerivAt (fun t => F (t,y))
      ((J (height (F (s,y)))).velocity (F (s,y))) s) →
    (∀ s y, ‖F (s,y)‖^2 = 1) → controls F δ C := by
  obtain ⟨C,η,hC,hη,h⟩ := uniform_distortion hp.middle hp.small
    (fun x hx => (hp.hp x hx).continuousWithinAt) hp.dp hp.dh hp.shape
  refine ⟨C,hC,fun F hr hc he hu x v t ht => ?_⟩
  rcases ht.eq_or_lt with rfl|ht'
  · simp only [mul_zero,Real.exp_zero,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) hC
  let Y := fun s : ℝ => F (s,x)
  let V := variation F x v
  have hseg (a) (ha : 0 < a) :
      Segment Y V (fun _ => 0) (fun s => J (height (Y s))) a t η := by
    constructor
    · intro s hs
      have h₀ := variation_deriv x v ((hc s (ha.trans_le hs.1) x).differentiableAt (by simp))
      have h₁ := orthogonal_deriv (fun u => hu s (move x v u)) h₀
      simpa only [move_zero] using h₁
    intro s hs
    have h₀ := ha.trans_le hs.1
    refine ⟨0,0,0,?_,?_,hasDerivAt_const _ _,?_,?_,?_⟩
    · rw [add_zero]; exact he s h₀ x
    · rw [add_zero]; exact mixed x v hc h₀ (he s h₀) hp hu
    all_goals simp only [norm_zero,abs_zero,length_zero]; positivity
  have hl := initial_variation hr x v
  have h₀ : Tendsto (fun a : ℝ => C * Real.exp (4*δ*(t-a)) * ‖V a‖)
      (𝓝[>] 0) (𝓝 (C * Real.exp (4*δ*t) * ‖V 0‖)) := by
    have hd : Tendsto (fun a : ℝ => t-a) (𝓝[>] 0) (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0) (a := 0)))
    exact (((hd.const_mul _).rexp).const_mul C).mul hl.norm
  apply ge_of_tendsto h₀
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht')] with a ha hb
  simpa only [length_zero] using h Y V (fun _ => 0) a t hb (hseg a ha)

end Rotation
end Vacuum.Exterior
