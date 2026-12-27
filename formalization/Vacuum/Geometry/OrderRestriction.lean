module

public import Vacuum.Geometry.WordIntegral
import Mathlib.Tactic.Linarith

/-!
Restriction to shorter Lie words. In particular a single set of
bounds suffices for every entry in the finite conormal hierarchy.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Filter Set Shell Complex

variable {n k : ℕ} {J : List Mode} {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {K : Set Vec}
    {D ε : ℝ} {x : Vec} {Y : Vec → Pack} {G : Vec → ℝ} {F : ℝ → ℝ → ℝ}

theorem ClassicalAt.weaken (h : ClassicalAt M E n x) (hk : k ≤ n) : ClassicalAt M E k x :=
  ⟨h.toNormalizedAt,h.annulus,h.vacuum,h.metric.of_le (Nat.cast_le.mpr (by omega)),
    fun i => (h.tetrad i).of_le (Nat.cast_le.mpr (by omega)),h.fixed⟩

theorem low_mono (hk : k ≤ n) : low k ≤ low n := by unfold low; omega

theorem curvatureSum_mono (hk : k ≤ n) (Y : Vec → Pack) (hx : Annular x) :
    curvatureSum k Y x ≤ curvatureSum n Y x := by
  rw [← curvature_total,← curvature_total]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (sumSq_mono hk _ _) ((curvature_allowed hx.band).nonneg i.val)

theorem derivativeInput_mono (hk : k ≤ n) (M : Lorentz) (E : Tetrad) (x : Vec) :
    derivativeInput k M E x ≤ derivativeInput n M E x :=
  add_le_add (add_le_add (sumSq_mono hk _ _) (sumSq_mono hk _ _)) (sumSq_mono hk _ _)

theorem LowAt.weaken (h : LowAt n M E x G F ε) (hk : k ≤ n) : LowAt k M E x G F ε :=
  ⟨h.point.weaken hk,(geometrySum_mono (low_mono hk) _ _ _).trans h.geom,
    (geometrySum_mono hk _ _ _).trans h.high,
    (mul_le_mul_of_nonneg_left (sumSq_mono (low_mono hk) _ _) (Band.pow_nonneg _)).trans h.top,
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => sumSq_mono (low_mono hk) _ _))
      (mag_nonneg ..)).trans h.lower⟩

theorem sumSq_cont {f : Scalar} (hf : ContDiffAt ℝ n f x) :
    ContinuousAt (sumSq n f) x := by
  unfold sumSq
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro I hI
  have hr := iter_reg I hf (n:=0) (by rw [zero_add]; exact (mem_bundle _ _).mp hI)
  exact continuous_normSq.continuousAt.comp hr.continuousAt

theorem ClassicalAt.derivative_cont (h : ClassicalAt M E n x) :
    ContinuousAt (derivativeInput n M E) x := by
  have hs (i : Slot) := sumSq_cont (du_reg (n:=n) h.P_reg i)
  exact ((hs 0).add (hs 2)).add (hs 3)

theorem ClassicalAt.curvature_cont (h : ClassicalAt M E n x) :
    ContinuousAt (curvatureSum n (W M E)) x := by
  have he : curvatureSum n (W M E) =
      fun y => packInputs.total (curvatureWeight (y 0/y 1)) n (W M E) y :=
    funext fun y => (curvature_total ..).symm
  rw [he]
  unfold Inputs.total
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro i _
  have hl : ContDiffAt ℝ n (packInputs.field i (W M E)) x :=
    (contDiffAt_pi.mp h.W_reg i).of_le (Nat.cast_le.mpr (by omega))
  apply ContinuousAt.mul _ (sumSq_cont hl)
  unfold curvatureWeight
  by_cases h₀ : packInputs.grade i = 0
  · simp only [h₀,↓reduceIte]
    exact (mag_reg (n:=0) (4/3) h.inside h.off).continuousAt
  by_cases h₁ : packInputs.grade i = 1
  · simp only [h₁,↓reduceIte,Nat.one_ne_zero]
    exact continuousAt_const
  · simp only [h₀,h₁,↓reduceIte]
    exact (mag_reg (n:=0) (-(1/2)) h.inside h.off).continuousAt

theorem ae_cont_measurable {f : Vec → ℝ} (h : ∀ᵐ x ∂ν, ContinuousAt f x) :
    AEStronglyMeasurable f ν := by
  let S := {x | ContinuousAt f x}
  have hs : ∀ᵐ x ∂ν, x ∈ S := h
  have ht : ContinuousOn f S := fun _ hx => hx.continuousWithinAt
  have hm := ht.aemeasurable (μ:=ν) (measurableSet_of_continuousAt _)
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hm
  exact hm.aestronglyMeasurable

theorem ShellNorms.weaken (h : ShellNorms n M E ν K D ε) (hk : k ≤ n) :
    ShellNorms k M E ν K D ε := by
  obtain ⟨G,F,hg,hf,ht⟩ := h.mixed
  have hs : ∀ᵐ x ∂ν, LowAt k M E x G F ε := ht.mono fun _ hx => hx.weaken hk
  have hc : Integrable (curvatureSum k (W M E)) ν := by
    apply h.curvature.mono' (ae_cont_measurable (hs.mono fun _ hx => hx.point.curvature_cont))
    filter_upwards [hs] with x hx
    rw [Real.norm_of_nonneg (curvatureSum_nonneg _ _ hx.point.annulus)]
    exact curvatureSum_mono hk _ hx.point.annulus
  have hd : Integrable (derivativeInput k M E) ν := by
    apply h.correction.mono' (ae_cont_measurable (hs.mono fun _ hx => hx.point.derivative_cont))
    filter_upwards [hs] with x hx
    rw [Real.norm_of_nonneg (derivativeInput_nonneg ..)]
    exact derivativeInput_mono hk _ _ _
  exact ⟨h.nonneg,h.small,h.region,h.volume_le,hc,
    (integral_mono_ae hc h.curvature
      (hs.mono fun _ hx => curvatureSum_mono hk _ hx.point.annulus)).trans h.curvature_le,hd,
    (integral_mono hd h.correction (derivativeInput_mono hk M E)).trans h.correction_le,
    G,F,hg,hf,hs⟩

end Vacuum.Geometry.Spin.Spherical.Calc
