module

public import Vacuum.Cap.CurrentGauss

/-! Physical density and the signed comparison inequality on a
closed positive working strip, with a multiplier common to both
charts. The directional derivative of the multiplier is retained
for cancellation with the regular core. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory

def coefficient := 16 * (10^11 * (1+(2*(1+(3:ℝ)))^2))

theorem coefficient_nonneg : 0 ≤ coefficient := by unfold coefficient; positivity

namespace Face

def weightedMass (P : Face) (A : Multiplier) (x : Vec) := A.val x * P.curvature x

def correctionFlux (P : Face) (C : Cutoff) (A : Multiplier) (x : Vec) :=
  D (P.flux C x) A.val x

def signed (P : Face) (C : Cutoff) (A : Multiplier) :=
  P.M.divergence (P.measured C A)

def physical (P : Face) (a b : ℝ) := blended (P.M.volumeOn (RatioBand.strip a b))

structure Control (P : Face) (a b : ℝ) (n : ℕ) (ε : ℝ) : Prop where
  small : ε ≤ 1/32768
  band : RatioBand.strip a b ⊆ RatioBand.full
  samples : ∀ x ∈ RatioBand.strip a b, P.Sample n x ε
  light : ∀ x ∈ RatioBand.strip a b, weightedLow n (W P.N P.F) x ≤ ε^2

namespace Control

variable {P : Face} {n : ℕ} {x : Vec} {a b ε : ℝ}
  (h : P.Control a b n ε)
include h

theorem domain : RatioBand.strip a b ⊆ P.M.domain :=
  fun _ hx => (h.samples _ hx).left.chart.here.inside

theorem bounds (hx : x ∈ RatioBand.strip a b) :
    1/64 ≤ P.M.volumeDensity x ∧ P.M.volumeDensity x ≤ 256 := by
  have hs := (h.samples x hx).left
  have hi : GeometrySmall n P.M P.E x (1/32) :=
    ⟨hs.small.annular,by norm_num,hs.small.bound.trans
      (pow_le_pow_left₀ hs.small.nonneg (by linarith only [h.small]) _)⟩
  exact ⟨hi.density_lower hs.chart.toNormalizedAt (h.band hx),
    hi.density_upper hs.chart.toNormalizedAt⟩

theorem reserve (hx : x ∈ RatioBand.strip a b) :
    Reserve P.M P.E n x ∧ Reserve P.N P.F n x := by
  have hl := (h.samples x hx).left.chart
  have hr := (h.samples x hx).right.chart
  exact ⟨⟨hl.toFrameTwo,hl.inside,hl.metric,hl.tetrad⟩,
    ⟨hr.toFrameTwo,hr.inside,hr.metric,hr.tetrad⟩⟩

theorem pointwise (hx : x ∈ RatioBand.strip a b) (C : Cutoff) (A : Multiplier) :
    P.signed C A x + C.μ/256 * P.weightedMass A x ≤
      2*coefficient * P.charge ε x + P.correctionFlux C A x := by
  have ht := h.samples x hx
  obtain ⟨hl,hr⟩ := h.reserve hx
  have he := annular ht.left.order ht.left.chart ht.right.chart ht.left.small.nonneg
    h.small (RatioBand.speed_max (h.band hx)) ht.left.small.bound ht.right.small.bound
    (h.light x hx) C
  have hf := (flux_reg hl hr ht.region.off C).differentiableAt one_ne_zero
  have hg := (A.regular x hl.patch_mem ht.region.off).differentiableAt one_ne_zero
  change P.M.divergence (P.flux C) x + C.μ/256 * P.curvature x ≤
    coefficient*P.charge ε x at he
  obtain ⟨ha,hb⟩ := A.range x ht.region
  unfold signed measured weightedMass correctionFlux
  rw [P.M.div_weight hg hf]
  linarith only [mul_le_mul_of_nonneg_left he ha,
    mul_le_mul_of_nonneg_right hb (mul_nonneg coefficient_nonneg (P.charge_nonneg ε x))]

theorem integrate {f : Vec → ℝ} (hc : ContinuousOn f (RatioBand.strip a b)) :
    Integrable f (P.physical a b) := by
  apply Integrable.mono_measure _ (blended_le _)
  apply (P.M.physical_integrable (RatioBand.compact a b).measurableSet h.domain).mpr
  exact ((P.M.volumeContinuous h.domain).mul hc).integrableOn_compact (RatioBand.compact a b)

theorem mass_cont (A : Multiplier) : ContinuousOn (P.weightedMass A) (RatioBand.strip a b) :=
  fun x hx => by
    have hp := h.samples x hx
    exact ((A.regular x hp.region.inside hp.region.off).continuousAt.mul
      hp.curvature_cont).continuousWithinAt

theorem signed_cont (C : Cutoff) (A : Multiplier) :
    ContinuousOn (P.signed C A) (RatioBand.strip a b) :=
  fun x hx => (Lorentz.div_cont (h.domain hx)
    (measured_reg (h.reserve hx).1 (h.reserve hx).2 (h.samples x hx).region.off C A)
      ).continuousWithinAt

theorem correction_cont (C : Cutoff) (A : Multiplier) :
    ContinuousOn (P.correctionFlux C A) (RatioBand.strip a b) := by
  intro x hx
  obtain ⟨hl,hr⟩ := h.reserve hx
  have hu := (h.samples x hx).region.off
  have hf := (flux_reg hl hr hu C).continuousAt
  have hd := (A.regular x hl.patch_mem hu).continuousAt_fderiv (by norm_num)
  exact (hd.clm_apply hf).continuousWithinAt

theorem charge_integral :
    Integrable (P.charge ε) (P.physical a b) ∧
      (∫ x, P.charge ε x ∂P.physical a b) ≤ 256 * ∫ x in RatioBand.strip a b, P.charge ε x := by
  have hv := (ae_restrict_mem (μ:=volume) (RatioBand.compact a b).measurableSet).mono
    (fun _ hx => (h.bounds hx).2)
  have hc : ContinuousOn (P.charge ε) (RatioBand.strip a b) :=
    fun _ hx => (h.samples _ hx).charge_cont.continuousWithinAt
  have hn (μ : Measure Vec) : 0 ≤ᵐ[μ] P.charge ε :=
    Eventually.of_forall (P.charge_nonneg ε)
  have hi : IntegrableOn (P.charge ε) (RatioBand.strip a b) :=
    hc.integrableOn_compact (RatioBand.compact a b)
  obtain ⟨hi',he⟩ := annular_integral (RatioBand.compact a b) h.domain hv hi (hn _) le_rfl
  exact ⟨hi'.mono_measure (blended_le _),
    (integral_mono_measure (blended_le _) (hn _) hi').trans he⟩

theorem mass_integral (A : Multiplier) :
    (Real.smoothTransition (2/9)/64) * (∫ x in RatioBand.strip a b, P.weightedMass A x)
      ≤ ∫ x, P.weightedMass A x ∂P.physical a b := by
  have hk := (RatioBand.compact a b).measurableSet
  have hv := (ae_restrict_mem (μ:=volume) hk).mono (fun _ hx => (h.bounds hx).1)
  have hn (x : Vec) (hx : x ∈ RatioBand.strip a b) : 0 ≤ P.weightedMass A x :=
    mul_nonneg (A.range x (h.samples x hx).region).1 (P.curvature_nonneg x)
  have hi : Integrable (P.weightedMass A) (P.M.volumeOn (RatioBand.strip a b)) := by
    apply (P.M.physical_integrable hk h.domain).mpr
    exact ((P.M.volumeContinuous h.domain).mul (h.mass_cont A)).integrableOn_compact
      (RatioBand.compact a b)
  have he := coordinate_integral (RatioBand.compact a b) h.domain hv
    ((h.mass_cont A).integrableOn_compact (μ:=volume) (RatioBand.compact a b))
    ((ae_restrict_mem hk).mono hn)
  have hh := blended_lower hi ((P.M.volume_mem hk).mono hn)
    ((P.M.volume_mem hk).mono fun _ hx => unit_mem a b hx)
  apply le_trans _ hh
  exact (mul_le_mul_of_nonneg_left he
    (div_nonneg partition_base.le (by norm_num : (0:ℝ) ≤ 64))).trans_eq (by ring)

theorem pointwise_integral (C : Cutoff) (A : Multiplier) :
    (∫ x, P.signed C A x ∂P.physical a b) +
      C.μ/256 * (∫ x, P.weightedMass A x ∂P.physical a b) ≤
      2*coefficient * (∫ x, P.charge ε x ∂P.physical a b) +
        (∫ x, P.correctionFlux C A x ∂P.physical a b) := by
  have hl := h.integrate (h.signed_cont C A)
  have ha := (h.integrate (h.mass_cont A)).const_mul (C.μ/256)
  have hr := h.charge_integral.1.const_mul (2*coefficient)
  have hb := h.integrate (h.correction_cont C A)
  rw [← integral_const_mul,← integral_const_mul,← integral_add hl ha,← integral_add hr hb]
  apply integral_mono_ae (hl.add ha) (hr.add hb)
  exact ((P.M.volume_mem (RatioBand.compact a b).measurableSet).filter_mono
    (ae_mono (blended_le _))).mono (fun _ hx => h.pointwise hx C A)

end Control
end Face
def constant (C : Cutoff) := C.μ/256*(Real.smoothTransition (2/9)/64)

theorem constant_pos (C : Cutoff) : 0 < constant C :=
  mul_pos (div_pos C.size.1 (by norm_num)) (div_pos partition_base (by norm_num))

def boxIntegral (a b : ℝ) (f : Vec → ℝ) := ∫ x in RatioBand.strip a b, f x

def pairIntegral (a b : ℝ) (f g : Vec → ℝ) := boxIntegral a b f + boxIntegral a b g

def timeChange (P : Face) (C : Cutoff) (A : Multiplier) (a b : ℝ) :=
  timeNet Wedge.ratio P.M (P.measured C A) (base a) (top b)

def remainder (P : Face) (C : Cutoff) (A : Multiplier) (a b : ℝ) :=
  ∫ x, P.correctionFlux C A x ∂P.physical a b

theorem face_integral {P : Face} {n : ℕ} {a b ε : ℝ}
    (h : P.Control a b n ε) (C : Cutoff) (A : Multiplier) :
    (∫ x, P.signed C A x ∂P.physical a b) +
      constant C * boxIntegral a b (P.weightedMass A) ≤
      512*coefficient * boxIntegral a b (P.charge ε) + remainder P C A a b := by
  have ht := mul_le_mul_of_nonneg_left (h.mass_integral A)
    (div_nonneg C.size.1.le (show (0:ℝ) ≤ 256 by norm_num))
  have hc := mul_le_mul_of_nonneg_left h.charge_integral.2 coefficient_nonneg
  unfold constant boxIntegral remainder
  linarith only [ht,hc,h.pointwise_integral C A]

theorem windows_integral {P Q : Face} {n : ℕ} {a b ε : ℝ} (w : Windows P Q a b)
    (h : P.Control a b n ε) (g : Q.Control a b n ε) (C : Cutoff) (A : Multiplier) :
    timeChange P C A a b + timeChange Q C A a b +
      constant C * pairIntegral a b (P.weightedMass A) (Q.weightedMass A) ≤
      512*coefficient * pairIntegral a b (P.charge ε) (Q.charge ε) +
        remainder P C A a b + remainder Q C A a b := by
  have he : (∫ x, P.signed C A x ∂P.physical a b) +
      (∫ x, Q.signed C A x ∂Q.physical a b) =
      timeChange P C A a b + timeChange Q C A a b := w.blended_gauss C A
  unfold pairIntegral
  linarith only [he,face_integral h C A,face_integral g C A]

end Vacuum.Cap.Comparison
