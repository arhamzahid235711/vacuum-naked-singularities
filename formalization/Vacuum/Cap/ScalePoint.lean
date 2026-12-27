module

public import Vacuum.Cap.BaseIntegral

/-! Pointwise scale flux and a mixed bound on complete incoming
sheets, including both entries of the physical comparison. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory Complex
open scoped Topology

variable {P Q : Face} {n : ℕ} {ε a b : ℝ} {x : Vec} {f : Scalar}

theorem Tied.neg (h : Tied f) : Tied (-f) := by
  apply ContinuousOn.congr (ContinuousOn.neg h)
  intro y _
  by_cases hz : y 0 = 0 <;> simp [closedValue,hz]

namespace Face

def swap (P : Face) : Face := ⟨P.N,P.M,P.F,P.E⟩

theorem observe_swap (P : Face) (t : U1) : P.swap.observable t = -P.observable t :=
  (neg_sub ..).symm

theorem angle_swap (P : Face) (t : U1) (i : Slot) :
    D (axis i) (P.swap.observable t) = -D (axis i) (P.observable t) := by
  funext y
  simp only [P.observe_swap,D,fderiv_neg,Pi.neg_apply]
  rfl

theorem Common.swap (h : P.Common) : P.swap.Common := by
  constructor
  · intro t
    rw [P.observe_swap]
    exact (h.value t).neg
  · intro i hi
    rw [P.angle_swap]
    exact (h.trace i hi).neg
  intro i hi
  rw [P.angle_swap]
  exact (h.shear i hi).neg

structure Pair (P : Face) (n : ℕ) (ε : ℝ) : Prop extends P.Positive n ε where
  other : ∃ F, MixedLow F (ε^2) ∧
    ∀ᵐ x ∂volume.restrict working, P.swap.major x ≤ F (x 1) (x 0)

theorem Pair.reverse (h : P.Pair n ε) : P.swap.Positive n ε :=
  ⟨h.small,fun x hx hu => ⟨(h.sample x hx hu).right,(h.sample x hx hu).left⟩,
    h.right,h.left,h.common.swap,h.second,h.first,h.other⟩

def scaleFlux (P : Face) (C : Cutoff) (A : Multiplier) (x : Vec) :=
  P.M.volumeDensity x * (P.measured C A x 1)

theorem scale_zero (h : NormalizedAt P.M P.E x) (hu : x 0 ≠ 0) (C : Cutoff) :
    0 ≤ P.flux C x 1 ∧ P.flux C x 1 ≤ x 1*(4*P.curvature x) := by
  have hc := h.chart hu
  obtain ⟨hl,hr⟩ := C.vFlux_bound hc P.delta P.diffCorrection
  simp only [D,ContinuousLinearMap.fderiv,coord_apply] at hl hr
  have hd : vDensity (x 0/x 1) (P.delta x) ≤ P.curvature x := by
    change _ ≤ Shell.density (x 0/x 1) (P.delta x)
    have ht := le_mul_of_one_le_left
      (add_nonneg (add_nonneg (normSq_nonneg (P.delta x 2)) (normSq_nonneg (P.delta x 3)))
        (normSq_nonneg (P.delta x 4))) hc.band.strong
    simp only [ratio,coord_apply] at ht
    unfold vDensity Shell.density
    linarith only [ht,normSq_nonneg (P.delta x 4)]
  exact ⟨(mul_nonneg hc.positive.le (mul_nonneg (div_nonneg C.size.1.le (by norm_num))
    (vDensity_nonneg ..))).trans hl,
    hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by norm_num))
      hc.positive.le)⟩

theorem measured_scale (h : NormalizedAt P.M P.E x) (ha : Annular x) (C : Cutoff)
    (A : Multiplier) :
    0 ≤ P.measured C A x 1 ∧ P.measured C A x 1 ≤ 16*P.curvature x := by
  obtain ⟨hl,hr⟩ := scale_zero (P:=P) h ha.off C
  obtain ⟨hp,hq⟩ := A.range x ha
  rw [measured,Pi.smul_apply,smul_eq_mul]
  refine ⟨mul_nonneg hp hl,(mul_le_mul hq hr hl (by norm_num)).trans ?_⟩
  have hh := mul_le_mul_of_nonneg_right ha.scale.2 (P.curvature_nonneg x)
  linarith only [hh]

theorem Pair.cost (h : P.Pair n ε) (hx : x ∈ working) (hu : x 0 ≠ 0) :
    P.curvature x ≤ 2*(P.major x + P.swap.major x + 4*ε^2*kernel (x 0)) := by
  have hs := h.sample _ hx hu
  have hn := hs.left.order
  have hc (Y : Vec → Pack) (hl : weightedLow n Y x ≤ ε^2) :
      curvatureSum 1 Y x ≤ Calc.extreme 1 Y x + 2*ε^2*kernel (x 0) := by
    apply low_curvature hs.region
    apply le_trans _ hl
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => sumSq_mono hn _ _))
      (mag_nonneg ..)
  have hh : curvatureSum 1 (W P.M P.E) x ≤ P.swap.major x + 2*ε^2*kernel (x 0) :=
    hc _ (h.left x hx hu)
  have ht : curvatureSum 1 (W P.N P.F) x ≤ P.major x + 2*ε^2*kernel (x 0) :=
    hc _ (h.right x hx hu)
  apply (Whole.difference_bound hs.region (W P.M P.E) (W P.N P.F) 1).trans
  linarith only [hh,ht]

theorem Pair.scaleFlux_le (h : P.Pair n ε) (hx : x ∈ working) (hu : x 0 ≠ 0)
    (C : Cutoff) (A : Multiplier) :
    P.scaleFlux C A x ≤ 8192*(P.major x + P.swap.major x + 4*ε^2*kernel (x 0)) := by
  have hm := h.sample _ hx hu
  have hs := hm.left
  have hg : GeometrySmall n P.M P.E x (1/32) := ⟨hm.region,by norm_num,
    hs.small.bound.trans (pow_le_pow_left₀ hs.small.nonneg (by linarith only [h.small]) _)⟩
  obtain ⟨hl,hr⟩ := measured_scale (P:=P) hs.chart.toNormalizedAt hm.region C A
  exact (mul_le_mul (hg.density_upper hs.chart.toNormalizedAt) hr hl (by norm_num)).trans
    (by linarith only [h.cost hx hu])

def priceCap (ε : ℝ) := 8192*(2+4*kernelMass)*ε^2

def Dominated (P : Face) (v ε : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, Integrable G ∧ (∀ u, 0 ≤ G u) ∧ (∫ u, G u) ≤ priceCap ε ∧
    ∀ x ∈ working, x 0 ≠ 0 → x 1 = v → ∀ C A, P.scaleFlux C A x ≤ G (x 0)

theorem Pair.dominated (h : P.Pair n ε) :
    ∀ᵐ v : ℝ, v ∈ rangeV → P.Dominated v ε := by
  filter_upwards [h.toPositive.whole.extreme,h.reverse.whole.extreme] with v h₁ h₂
  intro hv
  obtain ⟨F,hiF,hpF,hbF,hmF⟩ := h₁ hv
  obtain ⟨G,hiG,hpG,hbG,hmG⟩ := h₂ hv
  let H (u : ℝ) := 8192*(F u + G u + 4*ε^2*kernel u)
  have hiH : Integrable H := ((hiF.add hiG).add
    (kernel_finite.const_mul (4*ε^2))).const_mul 8192
  have hpH (u : ℝ) : 0 ≤ H u := mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (hpF u) (hpG u)) (mul_nonneg (by positivity) (kernel_nonneg _)))
  have hbH : (∫ u, H u) ≤ priceCap ε := by
    unfold H priceCap kernelMass
    have hi' : Integrable (fun u => F u + G u) volume := hiF.add hiG
    have hg' : Integrable (fun u => 4*ε^2*kernel u) volume :=
      kernel_finite.const_mul (4*ε^2)
    rw [integral_const_mul,integral_add hi' hg',integral_const_mul,integral_add hiF hiG]
    linarith only [hbF,hbG]
  refine ⟨H,hiH,hpH,hbH,?_⟩
  intro x hx hu he C A
  subst v
  have hd : (x 0,angles x) ∈ (Sheet.mk (x 1) hv).domain := by
    have hw := work_iff.mp ((place_angles x).symm ▸ hx)
    exact ⟨⟨lt_of_le_of_ne hw.2.1.1 (Ne.symm hu),hw.2.1.2⟩,hw.2.2⟩
  have hf := hmF _ hd
  have hg := hmG _ hd
  change P.major (place (x 0) (x 1) (angles x)) ≤ F (x 0) at hf
  change P.swap.major (place (x 0) (x 1) (angles x)) ≤ G (x 0) at hg
  rw [place_angles] at hf hg
  apply (h.scaleFlux_le hx hu C A).trans
  unfold H
  linarith only [hf,hg]

theorem scale_difference (P : Face) (C : Cutoff) (A : Multiplier) (x : Vec) :
    P.scaleFlux C A x = P.angularFlux C A 0 x - P.angularFlux C A 1 x := by
  simp only [scaleFlux,angularFlux,sloped_apply]
  ring

theorem OnOverlap.firstScale (h : P.OnOverlap Q x) (C : Cutoff) (A : Multiplier) :
    P.scaleFlux C A x =
      |(fderiv ℝ changeChart x).det| * Q.scaleFlux C A (changeChart x) := by
  rw [P.scale_difference,Q.scale_difference,h.north,h.north,mul_sub]

theorem OnOverlap.secondScale (h : P.OnOverlap Q (changeChart x))
    (hx : angles x ∈ punctured) (C : Cutoff) (A : Multiplier) :
    Q.scaleFlux C A x =
      |(fderiv ℝ changeChart x).det| * P.scaleFlux C A (changeChart x) := by
  rw [P.scale_difference,Q.scale_difference,h.south hx,h.south hx,mul_sub]

def tilt (P : Face) (C : Cutoff) (A : Multiplier) (x : Vec) :=
  x 1 * (partition x * P.scaleFlux C A x)

theorem tilt_nonneg (h : NormalizedAt P.M P.E x) (ha : Annular x) (C : Cutoff)
    (A : Multiplier) : 0 ≤ P.tilt C A x :=
  mul_nonneg ha.inside.2.le (mul_nonneg (partition_range _).1
    (mul_nonneg (P.M.volume_pos h.here.inside).le ((measured_scale (P:=P) h ha C A).1)))

end Face
theorem annular_of_window (ha : 0 < a) (hx : x ∈ window a (1/5)) : Annular x := by
  obtain ⟨hv,hs,_⟩ := window_iff.mp hx
  have hp := ha.trans_le hs.1
  exact ⟨hv,hp.ne',hs.2.trans (by norm_num),by rw [abs_of_pos hp]; linarith only [hs.2]⟩

namespace Windows

theorem tilt_nonneg (h : Windows P Q a (1/5)) (hx : x ∈ window a (1/5))
    (C : Cutoff) (A : Multiplier) :
    0 ≤ P.tilt C A x + Q.tilt C A x :=
  add_nonneg (Face.tilt_nonneg (h.primary.front.chart _ hx) (annular_of_window h.positive hx) C A)
    (Face.tilt_nonneg (h.primary.back.chart _ hx) (annular_of_window h.positive hx) C A)

theorem tilt_cont (h : Windows P Q a (1/5)) (C : Cutoff) (A : Multiplier) :
    ContinuousOn (fun x => P.tilt C A x + Q.tilt C A x) (window a (1/5)) := by
  have ht {R : Face} (h : Wedge.ratio.Regular R.M (R.measured C A)
      (base a) (top (1/5))) : ContinuousOn (R.tilt C A) (window a (1/5)) :=
    (continuous_apply 1).continuousOn.mul (partition_continuous.continuousOn.mul
      ((R.M.volumeContinuous h.domain).mul ((continuous_apply 1).comp_continuousOn h.cont)))
  exact (ht (h.north C A)).add (ht (h.south C A))

theorem scale_dominated (h : Windows P Q a (1/5))
    {v K : ℝ} (hv : v ∈ rangeV) (hk : 1 ≤ K) (hK : chartBound K)
    (hn : P.Dominated v ε) (hs : Q.Dominated v ε) :
    ∃ H : ℝ → ℝ, Integrable H ∧ (∀ t, 0 ≤ H t) ∧
      (∫ t, H t) ≤ 4*K*Face.priceCap ε ∧
        ∀ x ∈ window a (1/5), x 1 = v → ∀ C A, P.tilt C A x + Q.tilt C A x ≤ H (x 0/v) := by
  obtain ⟨F,hiF,hpF,hbF,hmF⟩ := hn
  obtain ⟨G,hiG,hpG,hbG,hmG⟩ := hs
  have hp := zero_lt_one.trans_le hv.1
  have h₀ := zero_le_one.trans hk
  let J (u : ℝ) := F u + G u
  have hiJ : Integrable J := hiF.add hiG
  have hpJ (u : ℝ) : 0 ≤ J u := add_nonneg (hpF _) (hpG _)
  let H (s : ℝ) := 2*K*v*J (s*v)
  have hi : Integrable H := (hiJ.comp_mul_right' hp.ne').const_mul _
  refine ⟨H,hi,fun _ => mul_nonneg (by positivity) (hpJ _),?_,?_⟩
  · unfold H
    rw [integral_const_mul,Measure.integral_comp_mul_right,abs_of_pos (inv_pos.mpr hp),
      smul_eq_mul,← mul_assoc, mul_inv_cancel_right₀ hp.ne']
    unfold J
    rw [integral_add hiF hiG]
    linarith only [mul_le_mul_of_nonneg_left hbF h₀,mul_le_mul_of_nonneg_left hbG h₀]
  intro x hx he C A
  have h₁ (y : Vec) (hy : y ∈ RatioBand.strip a (1/5)) (hte : y 1 = v) (hu : y 0 = x 0) :
      P.scaleFlux C A y ≤ J (x 0) ∧ Q.scaleFlux C A y ≤ J (x 0) := by
    have hw := working_subset h.positive.le le_rfl hy
    have ho := (annular_of_window h.positive (to_window _ _ hy)).off
    rw [← hu]
    exact ⟨(hmF _ hw ho hte C A).trans (le_add_of_nonneg_right (hpG _)),
      (hmG _ hw ho hte C A).trans (le_add_of_nonneg_left (hpF _))⟩

  have hy := h₁ x
  have hz := h₁ (changeChart x)
  have hg : changeChart x 1 = v := (change_v x).trans he
  have hu := localization (f:=P.scaleFlux C A) (g:=Q.scaleFlux C A)
    hk hK (hpJ (x 0)) h.positive.le le_rfl hx
    (fun hh => (hy hh he rfl).1) (fun hh => (hz hh hg (change_u x)).2)
    (fun hc => (h.overlap ⟨hx,hc⟩).firstScale C A)
  have hd := localization (f:=Q.scaleFlux C A) (g:=P.scaleFlux C A)
    hk hK (hpJ (x 0)) h.positive.le le_rfl hx
    (fun hh => (hy hh he rfl).2) (fun hh => (hz hh hg (change_u x)).1)
    (fun hc => (h.overlap (h.primary.box.change_strip ⟨hx,hc⟩)).secondScale (collar_point hc) C A)
  unfold Face.tilt H
  rw [he,div_mul_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hu hd) hp.le]

end Windows

end Vacuum.Cap.Comparison
