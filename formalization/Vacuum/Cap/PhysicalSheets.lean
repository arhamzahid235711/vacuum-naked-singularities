module

public import Vacuum.Cap.Fubini
public import Vacuum.Geometry.MixedSlice

/-! Passage from the outer mixed curvature norm and the ordinary
coordinate curvature sums to the hypotheses on almost all incoming
sheets. No exceptional radial set has to be removed before solving
the transport equations. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory Complex

variable {P Q : Face} {n : ℕ} {x : Vec} {ε v u : ℝ}

theorem disk_closure : closure (interior disk) = disk := by
  rw [disk,← pi_univ_Icc,interior_pi_set (finite_univ),closure_pi_set]
  exact pi_congr rfl (fun i _ => closure_interior_Icc (by norm_num))

theorem work_sample {hv : v ∈ rangeV} (hu : u ∈ (Sheet.mk v hv).interval)
    {z : Point} (hz : z ∈ disk) :
    place u v z ∈ working ∧ place u v z 0 ≠ 0 :=
  ⟨work_iff.mpr ⟨hv,⟨hu.1.le,hu.2⟩,hz⟩,hu.1.ne'⟩

theorem disk_bound {f : Point → ℝ} {r : ℝ} (hc : ContinuousOn f disk)
    (hh : ∀ᵐ z ∂volume.restrict disk, f z ≤ r) :
    ∀ z ∈ disk, f z ≤ r := by
  have he : (fun z => max (f z) r) =ᵐ[volume.restrict disk] fun _ => r :=
    hh.mono fun _ hz => max_eq_right hz
  exact fun z hz => (le_max_left _ _).trans_eq (Measure.eqOn_of_ae_eq he
    (hc.sup continuousOn_const) continuousOn_const disk_closure.symm.subset hz)

namespace Face

theorem Sample.major_cont (h : P.Sample n x ε) : ContinuousAt P.major x := by
  have hp := (mag_reg (n:=0) (4/3) h.left.chart.inside h.left.chart.off).continuousAt
  have hu : ContDiffAt ℝ (↑(1:ℕ)) (fun y => W P.N P.F y 0) x :=
    (contDiffAt_pi.mp h.right.chart.W_reg 0).of_le (by exact_mod_cast
      (show 1 ≤ n+1 by omega))
  exact hp.mul (sumSq_cont hu)

structure Whole (P : Face) (n : ℕ) (ε : ℝ) : Prop where
  sample : ∀ x ∈ working, x 0 ≠ 0 → P.Sample n x ε
  seam : ∀ᵐ v : ℝ, ∀ hv : v ∈ rangeV, ∀ᵐ z ∂volume.restrict disk, ∀ hz,
    P.InitialTrace ((Sheet.mk v hv).line z hz)
  first : IntegrableOn (curvatureSum n (W P.M P.E)) working
  second : IntegrableOn (curvatureSum n (W P.N P.F)) working
  mixed : ∃ F, MixedLow F (ε^2) ∧
    ∀ᵐ x ∂volume.restrict working, P.major x ≤ F (x 1) (x 0)

namespace Whole

variable (h : P.Whole n ε)
include h

theorem disk_cont {hv : v ∈ rangeV} (hu : u ∈ (Sheet.mk v hv).interval) :
    ContinuousOn (fun z => P.major (place u v z)) disk := by
  intro z hz
  obtain ⟨hw,ho⟩ := work_sample hu hz
  exact ((h.sample _ hw ho).major_cont.comp (place_regular u v z 1).continuousAt
    ).continuousWithinAt

theorem extreme :
    ∀ᵐ v : ℝ, ∀ hv, (Sheet.mk v hv).extremeBound P ε := by
  classical
  obtain ⟨F,hF,hm⟩ := h.mixed
  have ht := slice_ae ((ae_restrict_iff' working_measurable).mp hm)
  filter_upwards [ht,hF.slices] with v hh hv'
  intro hv
  let S := Sheet.mk v hv
  let Fits (u r : ℝ) := u ∈ S.interval → ∀ z ∈ disk, P.major (place u v z) ≤ r
  have fit (u : ℝ) : ∃ r, 0 ≤ r ∧ Fits u r := by
    by_cases hu : u ∈ S.interval
    · obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.disk_cont hu)
      exact ⟨|r|,abs_nonneg _,fun _ z hz => (le_abs_self _).trans
        ((hr z hz).trans (le_abs_self _))⟩
    exact ⟨0,le_rfl,fun ht => (hu ht).elim⟩
  choose R hr hg using fit
  let G (u : ℝ) := if Fits u (F v u) then F v u else R u
  have he : F v =ᵐ[volume] G := by
    filter_upwards [hh] with u hu
    have hf : Fits u (F v u) := by
      intro ht'
      apply disk_bound (h.disk_cont ht')
      filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem disk_measurable] with z hz hz'
      exact hz (work_sample ht' hz').1
    exact (ite_eq_left hf).symm
  refine ⟨G,hv'.1.congr he,?_,(integral_congr_ae he).symm.trans_le hv'.2,?_⟩
  · intro u
    unfold G
    split
    exact hF.nonneg _ _
    exact hr _
  · intro p hp
    have hi : Fits p.1 (G p.1) := by
      unfold G
      split
      assumption
      exact hg _
    exact hi hp.1 p.2 hp.2

omit h in
theorem difference_bound (hx : Annular x) (Y Z : Vec → Pack) (n : ℕ) :
    Shell.density (x 0/x 1) (Y x - Z x) ≤
      2 * (curvatureSum n Y x + curvatureSum n Z x) := by
  have hy := curvatureSum_mono (Nat.zero_le n) Y hx
  have hz := curvatureSum_mono (Nat.zero_le n) Z hx
  have hm (U : Vec → Pack) :
      curvatureSum 0 U x = Shell.density (x 0/x 1) (U x) := by
    simp [curvatureSum,bundle,iter]
  rw [hm] at hy hz
  have ht := mul_le_mul_of_nonneg_left (norm_sub (Y x 0) (Z x 0))
    (Band.pow_nonneg (x 0/x 1))
  have hh (i : Fin 5) := mul_le_mul_of_nonneg_left (norm_sub (Y x i) (Z x i))
    (zero_le_one.trans hx.band.strong)
  simp only [Shell.density,Pi.sub_apply] at hy hz ⊢
  linarith only [hy,hz,ht,hh 2,hh 3,hh 4,norm_sub (Y x 1) (Z x 1)]

theorem curvature_measurable :
    AEStronglyMeasurable P.curvature (volume.restrict working) := by
  let U := working ∩ {x | x 0 ≠ 0}
  have hm : MeasurableSet U := working_measurable.inter
    (isOpen_ne_fun (continuous_apply 0) continuous_const).measurableSet
  have hc : ContinuousOn P.curvature U := fun x hx =>
    (h.sample x hx.1 hx.2).curvature_cont.continuousWithinAt
  have he : U =ᵐ[volume] working := by
    filter_upwards [Wedge.away 0 0] with x hx
    exact ⟨fun ht => ht.1,fun hw => ⟨hw,hx⟩⟩
  rw [← Measure.restrict_congr_set he]
  exact hc.aestronglyMeasurable hm

theorem curvature : IntegrableOn P.curvature working := by
  apply ((h.first.add h.second).const_mul 2).mono' h.curvature_measurable
  filter_upwards [ae_restrict_mem working_measurable,
    ae_restrict_of_ae (Wedge.away 0 0)] with x hx hu
  rw [Real.norm_of_nonneg (P.curvature_nonneg x)]
  exact difference_bound (h.sample _ hx hu).region _ _ _

theorem rows : ∀ᵐ v : ℝ, ∀ hv, (Sheet.mk v hv).Rows P n ε := by
  filter_upwards [h.seam,(finite_fubini h.curvature).2.2] with v hv' hf
  intro hv
  refine ⟨?_,hv' hv,hf hv⟩
  intro u hu z hz
  obtain ⟨hw,ho⟩ := work_sample hu hz
  exact h.sample _ hw ho

theorem charge_cont (hx : x ∈ working) (hu : x 0 ≠ 0) : ContinuousAt (P.charge ε) x :=
  (h.sample _ hx hu).charge_cont

end Whole

end Face
structure Physical (P Q : Face) (n : ℕ) (ε : ℝ) : Prop where
  north : P.Whole n ε
  south : Q.Whole n ε
  coherent : ∀ v ∈ rangeV, ∀ u ∈ Ioc 0 (v/5), P.coherent Q u v

theorem Physical.double (h : Physical P Q n ε) :
    ∀ᵐ v : ℝ, ∀ hv, (Sheet.mk v hv).Double P Q n ε := by
  filter_upwards [h.north.rows,h.south.rows] with v h₁ h₂
  exact fun hv => ⟨h₁ hv,h₂ hv,h.coherent v hv⟩

end Vacuum.Cap.Comparison
