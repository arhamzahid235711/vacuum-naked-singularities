module

public import Vacuum.Analysis.MovingCut
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Recovering a transverse primitive through a moving cut

This file treats a classical approximation on a closed transverse interval.
It constructs a single limiting primitive from one endpoint value and an
integrable limiting derivative. In particular a separate integration
constant on the far side of the cut is excluded. The scalar weak derivative
identity is stated against all absolutely continuous test functions.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
namespace Vacuum.Junction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

/-- The candidate primitive in an affine coordinate with origin at a. -/
def primitive (a : ℝ) (A : E) (g : ℝ → E) (x : ℝ) : E :=
  A + ∫ t in a..x, g t

theorem difference {F f g : ℝ → E} {A : E} {x : ℝ} (hx : x ∈ Icc a b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt F (f t) t)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    ‖F x - primitive a A g x‖ ≤
      ‖F a - A‖ + ∫ t in Icc a b, ‖f t - g t‖ := by
  have hab := hx.1.trans hx.2
  have sub : uIcc a x ⊆ Icc a b := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc le_rfl hx.2
  have smaller : uIcc a x ⊆ uIcc a b := by rwa [uIcc_of_le hab]
  have ftx := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := x) (fun t ht => hd t (sub ht)) (hf.mono_set smaller)
  have eq : F x - primitive a A g x = F a - A + ∫ t in a..x, f t - g t := by
    rw [intervalIntegral.integral_sub (hf.mono_set smaller) (hg.mono_set smaller), ftx]
    unfold primitive
    abel
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => norm_nonneg _) ?_
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hf.sub hg).norm
  · exact Eventually.of_forall fun _ h => sub (uIoc_subset_uIcc h)

variable {ι D : Type*} {l : Filter ι} [NeBot l]

/-- Both convergence and absolute integrability on the entire transverse
interval. The limiting derivative is obtained in the strong topology. -/
theorem recover (hab : a ≤ b)
    {F f : ι → D → ℝ → E} {g : D → ℝ → E} {A : D → E}
    (hd : ∀ᶠ i in l, ∀ ξ t, t ∈ Icc a b → HasDerivAt (F i ξ) (f i ξ t) t)
    (hf : ∀ᶠ i in l, ∀ ξ, IntervalIntegrable (f i ξ) volume a b)
    (hm : ∀ ξ, AEStronglyMeasurable (g ξ) (volume.restrict (Icc a b)))
    (ha : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, ‖F i ξ a - A ξ‖ < ε)
    (hlim : MovingCut.RayLimit l (Icc a b) 1 f g) :
    (∀ ξ, IntervalIntegrable (g ξ) volume a b) ∧
    ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, ∀ x ∈ Icc a b,
      ‖F i ξ x - primitive a (A ξ) (g ξ) x‖ < ε := by
  have hg : ∀ ξ, IntervalIntegrable (g ξ) volume a b := by
    intro ξ
    obtain ⟨i, h1, h2⟩ := (hf.and (hlim 1 zero_lt_one)).exists
    have fi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (h1 ξ)
    have diff : IntegrableOn (fun t => ‖f i ξ t - g ξ t‖) (Icc a b) := by
      simpa only [Real.rpow_one] using (h2 ξ).1
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    apply Integrable.mono' (fi.norm.add diff) (hm ξ)
    refine Eventually.of_forall fun t => ?_
    change ‖g ξ t‖ ≤ ‖f i ξ t‖ + ‖f i ξ t - g ξ t‖
    rw [norm_sub_rev]
    exact norm_le_insert' _ _
  refine ⟨hg, ?_⟩
  intro ε hε
  have half := half_pos hε
  filter_upwards [hd, hf, ha _ half, hlim _ half] with i di fi ai li
  intro ξ x hx
  refine (difference hx (di ξ) (fi ξ) (hg ξ)).trans_lt ?_
  have upper := add_lt_add (ai ξ) (li ξ).2
  simpa only [Real.rpow_one, add_halves] using upper

/-- The common trace can be taken from either side. This also applies to
the affine Christoffel symbols written in one crossing coordinate chart. -/
theorem ac (A : ℝ) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
    AbsolutelyContinuousOnInterval (primitive a A g) a b := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => A) a b :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => A) (uIcc a b) from contDiffOn_const).absolutelyContinuousOnInterval
  exact hc.add (hg.absolutelyContinuousOnInterval_intervalIntegral (by simp))

/-- Integration by parts for the recovered primitive with its actual derivative.
The test function need not vanish at the front or at the endpoints. -/
theorem weak (A : ℝ) {g ψ : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hψ : AbsolutelyContinuousOnInterval ψ a b) :
    (∫ x in a..b, primitive a A g x * deriv ψ x) =
      primitive a A g b * ψ b - primitive a A g a * ψ a -
      ∫ x in a..b, g x * ψ x := by
  rw [(ac A hg).integral_mul_deriv_eq_deriv_mul hψ]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hg.ae_hasDerivAt_integral] with t ht h
  have hd : HasDerivAt (primitive a A g) (g t) t :=
    (ht (uIoc_subset_uIcc h) a (by simp)).const_add A
  exact congrArg (· * ψ t) hd.deriv

/-- Even with tests restricted to have zero endpoint values, no nonzero
coefficient of the Dirac mass at an interior cut can occur. -/
theorem no_atom (A : ℝ) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    {c w : ℝ} (hc : c ∈ Ioo a b)
    (hyp : ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ a b → ψ a = 0 → ψ b = 0 →
      (∫ x in a..b, primitive a A g x * deriv ψ x) =
        -(∫ x in a..b, g x * ψ x) - w * ψ c) :
    w = 0 := by
  let ψ := fun t : ℝ => (t-a)*(b-t)
  have hp : AbsolutelyContinuousOnInterval ψ a b :=
    (show ContDiffOn ℝ 1 ψ (uIcc a b) by unfold ψ; fun_prop).absolutelyContinuousOnInterval
  have ha : ψ a = 0 := by simp [ψ]
  have hb : ψ b = 0 := by simp [ψ]
  have he := hyp ψ hp ha hb
  rw [weak A hg hp, ha, hb] at he
  have hw : w * ψ c = 0 := by linarith
  exact (mul_eq_zero.mp hw).resolve_right
    (mul_pos (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)).ne'

omit [CompleteSpace E] in
/-- On either side the value at a moving point differs from the common
trace by a fixed power of its distance from the cut. The bound is uniform
in the anchor and in the position of the cut. -/
theorem trace_modulus {g : ℝ → E} {C R σ c h x : ℝ} (A : E)
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) (hC : 0 ≤ C) (hs : 0 < σ)
    (env : MovingCut.Envelope (Icc a b) R C σ c g)
    (hg : IntervalIntegrable g volume a b) (hsmall : |x - c| < h) (hR : h ≤ R) :
    ‖primitive a A g x - primitive a A g c‖ ≤ C * (2 * (h ^ σ / σ)) := by
  have hab := hc.1.trans hc.2
  have smaller : uIcc c x ⊆ Icc a b :=
    uIcc_subset_Icc hc hx
  have gc : IntervalIntegrable g volume a c := hg.mono_set (by
    rw [uIcc_of_le hc.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hc.2)
  have gx : IntervalIntegrable g volume c x := hg.mono_set (by
    rw [uIcc_of_le hab]; exact smaller)
  have p : primitive a A g x - primitive a A g c = ∫ t in c..x, g t := by
    unfold primitive
    rw [← intervalIntegral.integral_add_adjacent_intervals gc gx]
    abel
  rw [p]
  have hh := (abs_nonneg _).trans hsmall.le
  have ker := MovingCut.kernel_integral c hh hs
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have ub : ∀ᵐ t ∂(volume.restrict (uIoc c x)), ‖g t‖ ≤ C * MovingCut.kernel c h σ t := by
    have hout : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hout] with t ht hne
    have small : |t - c| < h := by
      rw [abs_lt] at hsmall ⊢
      rcases mem_uIoc.mp ht with hh' | hh' <;> constructor <;> linarith
    rw [MovingCut.kernel_near small]
    exact env _ (smaller (uIoc_subset_uIcc ht)) hne (small.trans_le hR)
  have hprod := ker.1.const_mul C
  have hsub := integral_mono_measure (Measure.restrict_le_self (s := uIoc c x))
    (Eventually.of_forall fun t => mul_nonneg hC (MovingCut.kernel_nonneg c h σ t)) hprod
  refine (integral_mono_ae gx.norm.def' hprod.integrableOn ub).trans (hsub.trans_eq ?_)
  rw [integral_const_mul, ker.2]

omit [CompleteSpace E] [NeBot l] in
/-- The primitive is continuous even at the moving cut. The convergence
quantifier is simultaneous in all directions. -/
theorem moving_trace {F : ι → D → ℝ → E} {g : D → ℝ → E} {A : D → E}
    {C R σ : ℝ} {c : ι → D → ℝ} {d : D → ℝ}
    (hC : 0 ≤ C) (hs : 0 < σ) (hR : 0 < R)
    (hd : ∀ ξ, d ξ ∈ Icc a b) (hc : ∀ᶠ i in l, ∀ ξ, c i ξ ∈ Icc a b)
    (env : ∀ ξ, MovingCut.Envelope (Icc a b) R C σ (d ξ) (g ξ))
    (hg : ∀ ξ, IntervalIntegrable (g ξ) volume a b)
    (centres : ∀ h > (0:ℝ), ∀ᶠ i in l, ∀ ξ, |c i ξ - d ξ| < h)
    (limit : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, ∀ x ∈ Icc a b,
      ‖F i ξ x - primitive a (A ξ) (g ξ) x‖ < ε) :
    ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ,
      ‖F i ξ (c i ξ) - primitive a (A ξ) (g ξ) (d ξ)‖ < ε := by
  intro ε hε
  have half := half_pos hε
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb := (((ht.rpow_const (p := σ) (.inr hs.le)).div_const σ).const_mul 2).const_mul C
  rw [Real.zero_rpow hs.ne', zero_div, mul_zero, mul_zero] at hb
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h, h1, h2, h3⟩ := (hpos.and ((ht.eventually (eventually_lt_nhds hR)).and
    (hb.eventually (eventually_lt_nhds half)))).exists
  filter_upwards [hc, centres h h1, limit _ half] with i ci cf hF
  intro ξ
  have estimate := trace_modulus (A ξ) (hd ξ) (ci ξ) hC hs (env ξ) (hg ξ) (cf ξ) h2.le
  have total := add_lt_add (hF ξ _ (ci ξ)) (lt_of_le_of_lt estimate h3)
  rw [add_halves] at total
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt total

/-- Absolute continuity and the full weak derivative identity, including an
explicit test for a point mass at the interface. -/
def NoImpulse (a b c : ℝ) (P g : ℝ → ℝ) : Prop :=
  IntervalIntegrable g volume a b ∧ AbsolutelyContinuousOnInterval P a b ∧
  (∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ a b →
    (∫ x in a..b, P x * deriv ψ x) = P b * ψ b - P a * ψ a - ∫ x in a..b, g x * ψ x) ∧
  (∀ w : ℝ, (∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ a b → ψ a = 0 → ψ b = 0 →
    (∫ x in a..b, P x * deriv ψ x) = -(∫ x in a..b, g x * ψ x) - w * ψ c) → w = 0)

/-- A scalar transverse junction on a compact affine interval. One anchor
suffices. No value of the derivative at either cut, nor any jump condition
for the primitive, is among the assumptions. -/
theorem junction (hab : a ≤ b) {C R σ : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hs : 0 < σ)
    {F f : ι → D → ℝ → ℝ} {g : D → ℝ → ℝ} {A : D → ℝ}
    {c : ι → D → ℝ} {d : D → ℝ}
    (hd : ∀ ξ, d ξ ∈ Ioo a b) (hc : ∀ᶠ i in l, ∀ ξ, c i ξ ∈ Icc a b)
    (hc1 : ∀ᶠ i in l, ∀ ξ, Continuous (f i ξ) ∧
      ∀ t ∈ Icc a b, HasDerivAt (F i ξ) (f i ξ t) t)
    (ha : ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, ‖F i ξ a - A ξ‖ < ε)
    (hm : ∀ ξ, Measurable (g ξ))
    (hf : ∀ᶠ i in l, ∀ ξ, MovingCut.Envelope (Icc a b) R C σ (c i ξ) (f i ξ))
    (hg : ∀ ξ, MovingCut.Envelope (Icc a b) R C σ (d ξ) (g ξ))
    (centres : ∀ h > (0:ℝ), ∀ᶠ i in l, ∀ ξ, |c i ξ - d ξ| < h)
    (away : ∀ h > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, ∀ x ∈ Icc a b,
      h ≤ |x - d ξ| → ‖f i ξ x - g ξ x‖ ≤ ε) :
    let P := fun ξ => primitive a (A ξ) (g ξ)
    (∀ p : ℝ, 1 ≤ p → p * (1 - σ) < 1 → MovingCut.RayLimit l (Icc a b) p f g) ∧
    (∀ ξ, NoImpulse a b (d ξ) (P ξ) (g ξ)) ∧
    (∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, ∀ x ∈ Icc a b, ‖F i ξ x - P ξ x‖ < ε) ∧
    (∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ ξ, ‖F i ξ (c i ξ) - P ξ (d ξ)‖ < ε) := by
  have hlim (p : ℝ) (hp : 1 ≤ p) (hal : p * (1 - σ) < 1) :
      MovingCut.RayLimit l (Icc a b) p f g := by
    refine MovingCut.strong measurableSet_Icc (measure_Icc_lt_top.ne) hp (sub_pos.mpr hal)
      hC hR hf hg ?_ centres away
    filter_upwards [hc1] with i hi
    intro ξ
    exact ((hi ξ).1.measurable.sub (hm ξ)).norm.aemeasurable
  have hi := recover hab (hc1.mono fun _ he ξ => (he ξ).2)
    (hc1.mono fun _ he ξ => (he ξ).1.intervalIntegrable _ _)
    (fun ξ => (hm ξ).aestronglyMeasurable) ha (hlim 1 le_rfl (by linarith))
  exact ⟨hlim, fun ξ => ⟨hi.1 ξ, ac _ (hi.1 ξ), fun _ => weak _ (hi.1 ξ),
    fun _ => no_atom _ (hi.1 ξ) (hd ξ)⟩, hi.2, moving_trace hC hs hR
    (fun ξ => Ioo_subset_Icc_self (hd ξ)) hc hg hi.1 centres hi.2⟩

end Vacuum.Junction
