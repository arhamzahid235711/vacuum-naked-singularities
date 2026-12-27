module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Strong convergence across a moving affine cut

The front may move with the approximation and with the ray. The estimates
use the same exponent and constant on all rays. The singularity at the
front is allowed to be unbounded. No value there affects the integrals.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace Vacuum.MovingCut

/-- Local power majorant on a symmetric strip about the cut. -/
def kernel (c h α : ℝ) : ℝ → ℝ :=
  (Ioc (c - h) (c + h)).indicator (fun x => |x - c| ^ (α - 1))

theorem kernel_nonneg (c h α x : ℝ) : 0 ≤ kernel c h α x :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

theorem kernel_near {c h α x : ℝ} (hx : |x - c| < h) :
    kernel c h α x = |x - c| ^ (α - 1) := by
  apply indicator_of_mem
  rw [abs_lt] at hx
  exact ⟨by linarith, by linarith⟩

/-- Exact two-sided estimate, including a possibly singular centre. -/
theorem kernel_integral (c : ℝ) {h α : ℝ} (hh : 0 ≤ h) (ha : 0 < α) :
    Integrable (kernel c h α) ∧
    (∫ x, kernel c h α x) = 2 * (h ^ α / α) := by
  let g := fun x : ℝ => |x - c| ^ (α - 1)
  have hp : -1 < α - 1 := by linarith
  have hi : IntervalIntegrable (fun r => r ^ (α - 1)) volume 0 h :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hl : IntervalIntegrable g volume (c - h) c := by
    have ht := (hi.comp_sub_left c).symm
    rw [sub_zero] at ht
    refine ht.congr ?_
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    simp [g, abs_of_nonpos (sub_nonpos.mpr hx.2)]
  have hr : IntervalIntegrable g volume c (c + h) := by
    have ht := hi.comp_sub_right c
    rw [zero_add, add_comm h] at ht
    refine ht.congr ?_
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    simp [g, abs_of_pos (sub_pos.mpr hx.1)]
  have hi' : IntegrableOn g (Ioc (c - h) (c + h)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hl.trans hr)
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr hi', ?_⟩
  change (∫ x, (Ioc (c - h) (c + h)).indicator g x) = _
  rw [integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : c-h ≤ c+h),
      ← intervalIntegral.integral_add_adjacent_intervals hl hr]
  have powint : (∫ r in (0 : ℝ)..h, r ^ (α-1)) = h ^ α / α := by
    rw [integral_rpow (.inl hp)]
    simp [Real.zero_rpow ha.ne']
  have lh : (∫ x in (c - h)..c, g x) = h ^ α / α := by
    have sub := intervalIntegral.integral_comp_sub_left (a := 0) (b := h) g c
    rw [sub_zero] at sub
    rw [← sub, ← powint]
    apply intervalIntegral.integral_congr
    intro r hm
    rw [uIcc_of_le hh] at hm
    simp [g, abs_of_nonneg hm.1]
  have rh : (∫ x in c..(c + h), g x) = h ^ α / α := by
    have add := intervalIntegral.integral_comp_add_left (a := 0) (b := h) g c
    rw [add_zero] at add
    rw [← add, ← powint]
    apply intervalIntegral.integral_congr
    intro r hm
    rw [uIcc_of_le hh] at hm
    simp [g, abs_of_nonneg hm.1]
  rw [lh, rh, two_mul]

/-- The comparison works on any measurable portion of the affine interval.
The cut can be on its boundary. Integrability is part of the conclusion. -/
theorem integrate_pair {s : Set ℝ} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    {u : ℝ → ℝ} (hm : AEMeasurable u (volume.restrict s)) (hu : ∀ x, 0 ≤ u x)
    {c d h α K η : ℝ} (hh : 0 ≤ h) (ha : 0 < α) (hK : 0 ≤ K)
    (hbound : ∀ x ∈ s, x ≠ c → x ≠ d →
        u x ≤ η + K * (kernel c h α x + kernel d h α x)) :
    IntegrableOn u s ∧
    (∫ x in s, u x) ≤ volume.real s * η + K * (4 * (h ^ α / α)) := by
  have hc := kernel_integral c hh ha
  have hd := kernel_integral d hh ha
  have hc' : IntegrableOn (kernel c h α) s := hc.1.integrableOn
  have hd' : IntegrableOn (kernel d h α) s := hd.1.integrableOn
  have he : IntegrableOn (fun _ : ℝ => η) s := integrableOn_const hfin
  have both : IntegrableOn (fun x => kernel c h α x + kernel d h α x) s := hc'.add hd'
  have hi : IntegrableOn (fun x => η + K * (kernel c h α x + kernel d h α x)) s :=
    he.add (both.const_mul K)
  have ae_out (v : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ v := by simp [ae_iff]
  have maj : ∀ᵐ x ∂(volume.restrict s), u x ≤ η + K * (kernel c h α x + kernel d h α x) := by
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (ae_out c),
      ae_restrict_of_ae (ae_out d)] with x hx hx' hx''
    exact hbound x hx hx' hx''
  have hI : IntegrableOn u s := by
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    filter_upwards [maj] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hu x)] using hx
  refine ⟨hI, (integral_mono_ae hI hi maj).trans ?_⟩
  rw [integral_add he (both.const_mul K), integral_const_mul, integral_add hc' hd',
    setIntegral_const, smul_eq_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hK)
  have ec := integral_mono_measure (Measure.restrict_le_self (μ := volume) (s := s))
    (Eventually.of_forall (kernel_nonneg c h α)) hc.1
  have ed := integral_mono_measure (Measure.restrict_le_self (μ := volume) (s := s))
    (Eventually.of_forall (kernel_nonneg d h α)) hd.1
  rw [hc.2] at ec
  rw [hd.2] at ed
  linarith

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise power bound on the punctured neighbourhood within the domain. -/
def Envelope (s : Set ℝ) (R C σ c : ℝ) (f : ℝ → E) : Prop :=
  ∀ x ∈ s, x ≠ c → |x - c| < R → ‖f x‖ ≤ C * |x - c| ^ (σ - 1)

theorem Envelope.pow {f : ℝ → E} {s : Set ℝ} {R C σ c p x : ℝ}
    (h : Envelope s R C σ c f) (hc : 0 ≤ C) (hp : 0 ≤ p)
    (hx : x ∈ s) (hne : x ≠ c) (hnear : |x - c| < R) :
    ‖f x‖ ^ p ≤ C ^ p * |x - c| ^ ((1 - p * (1 - σ)) - 1) := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (h x hx hne hnear) hp).trans_eq ?_
  rw [Real.mul_rpow hc (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), show (σ - 1)*p = (1 - p * (1-σ)) - 1 by ring]

private theorem power_diff (u v : E) {p : ℝ} (hp : 0 ≤ p) :
    ‖u - v‖ ^ p ≤ (2:ℝ) ^ p * (‖u‖ ^ p + ‖v‖ ^ p) := by
  have b : ‖u - v‖ ≤ 2 * max ‖u‖ ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (Real.rpow_le_rpow (norm_nonneg _) b hp).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total ‖u‖ ‖v‖ with hv | hu
  · rw [max_eq_right hv]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hu]
    exact le_add_of_nonneg_right (by positivity)

/-- A two-front estimate. The exceptional region is the union of strips
about the two cuts. Its contribution is uniform in the locations of both. -/
theorem pair_bound {s : Set ℝ} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    {p σ R C : ℝ} (hp : 1 ≤ p) (ha : 0 < 1 - p * (1 - σ)) (hC : 0 ≤ C)
    {f g : ℝ → E} {c d h η : ℝ} (hf : Envelope s R C σ c f)
    (hg : Envelope s R C σ d g) (hm : AEMeasurable (fun x => ‖f x - g x‖) (volume.restrict s))
    (hη : 0 ≤ η) (hR : 2*h ≤ R) (hcd : |c - d| < h)
    (uniform : ∀ x ∈ s, h ≤ |x - c| → h ≤ |x - d| → ‖f x - g x‖ ≤ min 1 η) :
    IntegrableOn (fun x => ‖f x - g x‖ ^ p) s ∧
    (∫ x in s, ‖f x - g x‖ ^ p) ≤ volume.real s * η +
      (2 ^ p * C ^ p) * (4 * ((2*h) ^ (1 - p * (1 - σ)) / (1 - p * (1 - σ)))) := by
  have hh := (abs_nonneg _).trans hcd.le
  have hp' : 0 ≤ p := by linarith
  refine integrate_pair (c := c) (d := d) hs hfin (hm.pow_const _) (by intros; positivity)
    (by positivity) ha (by positivity) ?_
  intro x hx hxc hxd
  by_cases hfar : h ≤ |x-c| ∧ h ≤ |x-d|
  · have hw := uniform x hx hfar.1 hfar.2
    have hw' := Real.rpow_le_self_of_le_one (norm_nonneg _) (le_min_iff.mp hw).1 hp
    exact (hw'.trans (le_min_iff.mp hw).2).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (add_nonneg (kernel_nonneg _ _ _ _) (kernel_nonneg _ _ _ _))))
  have both : |x-c| < 2*h ∧ |x-d| < 2*h := by
    have a := abs_sub_le x c d
    have b := abs_sub_le x d c
    rw [abs_sub_comm d c] at b
    grind
  rw [kernel_near both.1, kernel_near both.2]
  refine (power_diff (f x) (g x) hp').trans (le_add_of_nonneg_of_le hη ?_)
  rw [mul_assoc, mul_add (C ^ p)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hf.pow hC hp' hx hxc (both.1.trans_le hR))
    (hg.pow hC hp' hx hxd (both.2.trans_le hR))) (by positivity)

variable {ι D : Type*}

/-- Uniform control of the pth integrals, including their finiteness.
This quantifier order allows a different worst ray at every scale. -/
def RayLimit (l : Filter ι) (s : Set ℝ) (p : ℝ) (f : ι → D → ℝ → E)
    (g : D → ℝ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ ξ,
    IntegrableOn (fun x => ‖f i ξ x - g ξ x‖ ^ p) s ∧
    (∫ x in s, ‖f i ξ x - g ξ x‖ ^ p) < ε

/-- Uniform off-cut convergence and a moving power envelope imply strong
raywise convergence with the supremum over directions outside the integral.
The index may range over all positive repair radii tending to zero. -/
theorem strong {l : Filter ι} {s : Set ℝ} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    {p σ R C : ℝ} (hp : 1 ≤ p) (ha : 0 < 1 - p * (1 - σ))
    (hC : 0 ≤ C) (hR : 0 < R)
    {f : ι → D → ℝ → E} {g : D → ℝ → E} {c : ι → D → ℝ} {d : D → ℝ}
    (hf : ∀ᶠ i in l, ∀ ξ, Envelope s R C σ (c i ξ) (f i ξ))
    (hg : ∀ ξ, Envelope s R C σ (d ξ) (g ξ))
    (hm : ∀ᶠ i in l, ∀ ξ, AEMeasurable (fun x => ‖f i ξ x - g ξ x‖) (volume.restrict s))
    (centres : ∀ h > (0:ℝ), ∀ᶠ i in l, ∀ ξ, |c i ξ - d ξ| < h)
    (away : ∀ h > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, ∀ x ∈ s,
      h ≤ |x - d ξ| → ‖f i ξ x - g ξ x‖ ≤ ε) :
    RayLimit l s p f g := by
  intro ε hε
  let α := 1 - p * (1 - σ)
  let B := fun h : ℝ => volume.real s * h + (2 ^ p * C ^ p) * (4 * ((2*h) ^ α / α))
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi : Tendsto (fun h : ℝ => (2:ℝ) * h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (2:ℝ)
  have hb : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hpw := hi.rpow_const (p := α) (.inr ha.le)
    rw [Real.zero_rpow ha.ne'] at hpw
    simpa [B] using (ht.const_mul (volume.real s)).add
      (((hpw.div_const α).const_mul 4).const_mul (2^p * C^p))
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h, h1, h2, h3⟩ :=
    (hpos.and ((hi.eventually (eventually_lt_nhds hR)).and
      (hb.eventually (eventually_lt_nhds hε)))).exists
  filter_upwards [hf, hm, centres h h1, away h h1 (min 1 h) (by positivity)]
    with i he hme hc ho
  intro ξ
  have hpair := pair_bound hs hfin hp ha hC (he ξ) (hg ξ) (hme ξ)
    h1.le h2.le (hc ξ) (fun x hx _ hd => ho ξ x hx hd)
  exact ⟨hpair.1, lt_of_le_of_lt hpair.2 h3⟩

end Vacuum.MovingCut
