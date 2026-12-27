module

public import Vacuum.Cap.ScalePoint

/-! Scale sections, first on strictly positive closed truncations.
A bound on almost every scale extends to the exact endpoint faces
without requiring the high pointwise estimate on those faces. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory Complex
open scoped Topology

variable {P Q : Face} {n : ℕ} {ε a b v : ℝ} {x : Vec}

def clockDomain (a : ℝ) := faceSet (base a) (top (1/5)) 1
def clockMap (v : ℝ) (y : FacePoint) := Wedge.ratio.map (liftFace 1 v y)
def largeDisk : Set Point := Icc (fun _ => -2) (fun _ => 2)
def clockProduct (a : ℝ) := Icc a (1/5) ×ˢ largeDisk

def splitClock : FacePoint ≃ᵐ ℝ × Point :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0

theorem clock_preserving : MeasurePreserving splitClock volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0

theorem split_clock (x : FacePoint) : splitClock x = (x 0,![x 1,x 2]) := by
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

theorem clock_domain (a : ℝ) : clockDomain a = splitClock ⁻¹' clockProduct a := by
  ext y
  rw [mem_preimage,split_clock]
  constructor
  · intro hy
    refine ⟨⟨hy.1 0,hy.2 0⟩,?_,?_⟩
    · intro i
      fin_cases i
      exact hy.1 1
      exact hy.1 2
    intro i
    fin_cases i
    exact hy.2 1
    exact hy.2 2
  rintro ⟨hs,hz⟩
  constructor
  · intro i
    fin_cases i
    exact hs.1
    exact hz.1 0
    exact hz.1 1
  intro i
  fin_cases i
  exact hs.2
  exact hz.2 0
  exact hz.2 1

theorem clock_compact (a : ℝ) : IsCompact (clockDomain a) := isCompact_Icc

theorem clock_cont : Continuous (fun p : ℝ × FacePoint => clockMap p.1 p.2) := by
  apply Wedge.ratio.map_cont.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (show Continuous (fun p : ℝ × FacePoint => p.2 0) by fun_prop)
  · exact continuous_fst
  · exact (show Continuous (fun p : ℝ × FacePoint => p.2 1) by fun_prop)
  exact (show Continuous (fun p : ℝ × FacePoint => p.2 2) by fun_prop)

theorem clock_inside (hv : v ∈ rangeV) {y : FacePoint} (hy : y ∈ clockDomain a) :
    clockMap v y ∈ window a (1/5) :=
  strip_face (show v ∈ Icc (base a 1) (top (1/5) 1) from hv) hy

theorem read_clock (v : ℝ) (y : FacePoint) :
    clockMap v y 1 = v ∧ clockMap v y 0 = y 0 * v := by
  rw [clockMap,Wedge.map_one,Wedge.map_zero,RatioBand.width]
  exact ⟨rfl,rfl⟩

theorem clock_integral {H : ℝ → ℝ} (hi : Integrable H) (a : ℝ) :
    IntegrableOn (fun y : FacePoint => H (y 0)) (clockDomain a) ∧
    (∫ y in clockDomain a, H (y 0)) =
      (∫ t in Icc a (1/5), H t)*volume.real largeDisk := by
  have : IsFiniteMeasure (volume.restrict largeDisk) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let T (p : ℝ × Point) := H p.1
  have ht : IntegrableOn T (clockProduct a) := by
    rw [IntegrableOn,clockProduct,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact (hi.restrict (s:=Icc a (1/5))).comp_fst _
  rw [clock_domain]
  refine ⟨(clock_preserving.integrableOn_comp_preimage
    splitClock.measurableEmbedding).mpr ht,?_⟩
  apply (clock_preserving.setIntegral_preimage_emb
    splitClock.measurableEmbedding T (clockProduct a)).trans
  rw [IntegrableOn,clockProduct,Measure.volume_eq_prod,← Measure.prod_restrict] at ht
  rw [clockProduct,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod _ ht]
  simp only [T,setIntegral_const,smul_eq_mul]
  rw [integral_const_mul,mul_comm]

def timeFlow (P Q : Face) (C : Cutoff) (A : Multiplier) (v : ℝ) (y : FacePoint) :=
  P.tilt C A (clockMap v y) + Q.tilt C A (clockMap v y)

def timeFlux (P Q : Face) (C : Cutoff) (A : Multiplier) (a v : ℝ) :=
  ∫ y in clockDomain a, timeFlow P Q C A v y

namespace Windows

variable (h : Windows P Q a (1/5)) (C : Cutoff) (A : Multiplier)
include h

theorem flow_cont :
    ContinuousOn (fun p : ℝ × FacePoint => timeFlow P Q C A p.1 p.2)
      (rangeV ×ˢ clockDomain a) :=
  (h.tilt_cont C A).comp clock_cont.continuousOn (fun _ hp => clock_inside hp.1 hp.2)

theorem flow_finite (hv : v ∈ rangeV) :
    IntegrableOn (timeFlow P Q C A v) (clockDomain a) :=
  ((h.flow_cont C A).comp (f:=fun y => (v,y)) (by fun_prop)
    (fun _ hh => ⟨hv,hh⟩)).integrableOn_compact (clock_compact a)

theorem flow_nonneg (hv : v ∈ rangeV) :
    0 ≤ timeFlux P Q C A a v :=
  setIntegral_nonneg measurableSet_Icc
    (fun _ hy => h.tilt_nonneg (clock_inside hv hy) C A)

theorem time_cont : ContinuousOn (timeFlux P Q C A a) rangeV := by
  have hf := h.flow_cont C A
  have hc : IsCompact (rangeV ×ˢ clockDomain a) := isCompact_Icc.prod (clock_compact a)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hf
  apply continuousOn_of_dominated (F:=timeFlow P Q C A) (bound:=fun _ => D)
  · exact fun _ hv => (h.flow_finite C A hv).aestronglyMeasurable
  · intro t ht
    exact (ae_restrict_mem measurableSet_Icc).mono fun y hy => hD (t,y) ⟨ht,hy⟩
  · exact integrableOn_const (clock_compact a).measure_lt_top.ne
  exact (ae_restrict_mem measurableSet_Icc).mono fun y hy =>
    hf.comp (f:=fun t => (t,y)) (by fun_prop) (fun _ ht => ⟨ht,hy⟩)

theorem time_bound₀ {K : ℝ} (hv : v ∈ rangeV) (hk : 1 ≤ K) (hK : chartBound K)
    (hn : P.Dominated v ε) (hs : Q.Dominated v ε) :
    timeFlux P Q C A a v ≤ 4*K*Face.priceCap ε * volume.real largeDisk := by
  obtain ⟨H,hi,hp,hb,hm⟩ := h.scale_dominated hv hk hK hn hs
  obtain ⟨hh,he⟩ := clock_integral hi a
  apply (setIntegral_mono_on (h.flow_finite C A hv) hh measurableSet_Icc ?_).trans
  · rw [he]
    exact mul_le_mul_of_nonneg_right
      ((setIntegral_le_integral hi (Eventually.of_forall hp)).trans hb) measureReal_nonneg
  intro y hy
  have ht := hm _ (clock_inside hv hy) (read_clock v y).1 C A
  rw [(read_clock v y).2,mul_div_cancel_right₀ _ (zero_lt_one.trans_le hv.1).ne'] at ht
  exact ht

theorem time_bound {K : ℝ} (hv : v ∈ rangeV) (hk : 1 ≤ K) (hK : chartBound K)
    (hn : P.Pair n ε) (hs : Q.Pair n ε) :
    timeFlux P Q C A a v ≤ 4*K*Face.priceCap ε * volume.real largeDisk := by
  let D := 4*K*Face.priceCap ε * volume.real largeDisk
  have hh : (fun t => max (timeFlux P Q C A a t) D) =ᵐ[volume.restrict rangeV] fun _ => D := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hn.dominated,ae_restrict_of_ae hs.dominated] with t ht hp hq
    exact max_eq_right (h.time_bound₀ C A ht hk hK (hp ht) (hq ht))
  have hm : rangeV ⊆ closure (interior rangeV) :=
    (closure_interior_Icc (by norm_num : (1:ℝ) ≠ 2)).symm.subset
  exact (le_max_left _ _).trans_eq (Measure.eqOn_of_ae_eq hh
    ((h.time_cont C A).sup continuousOn_const) continuousOn_const hm hv)

omit h in
theorem time_single {R : Face} (hv : v ∈ rangeV)
    (g : Wedge.ratio.Regular R.M (R.measured C A) (base a) (top (1/5))) :
    let F := fun y => R.tilt C A (clockMap v y)
    IntegrableOn F (clockDomain a) ∧ (∫ y in clockDomain a, F y) =
      Wedge.ratio.face R.M (localize (R.measured C A)) (base a) (top (1/5)) 1 v := by
  have ht : ContinuousOn (R.tilt C A) (window a (1/5)) :=
    (continuous_apply 1).continuousOn.mul (partition_continuous.continuousOn.mul
      ((R.M.volumeContinuous g.domain).mul ((continuous_apply 1).comp_continuousOn g.cont)))
  have hc : Continuous (clockMap v) := clock_cont.comp (f:=fun y => (v,y)) (by fun_prop)
  refine ⟨(ht.comp hc.continuousOn (fun _ hy => clock_inside hv hy)).integrableOn_compact
    (clock_compact a),?_⟩
  rw [null_face]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  simp only [Face.tilt,Face.scaleFlux,(read_clock v y).1,localize,Pi.smul_apply,smul_eq_mul]
  simp only [clockMap,Wedge.ratio]
  ring

theorem time_pair (hv : v ∈ rangeV) :
    timeFlux P Q C A a v =
      Wedge.ratio.face P.M (localize (P.measured C A)) (base a) (top (1/5)) 1 v +
      Wedge.ratio.face Q.M (localize (Q.measured C A)) (base a) (top (1/5)) 1 v := by
  obtain ⟨hp,hp'⟩ := time_single C A hv (h.north C A)
  obtain ⟨hq,hq'⟩ := time_single C A hv (h.south C A)
  exact (integral_add hp hq).trans (congrArg₂ (·+·) hp' hq')

omit h in
theorem upper_zero (P : Face) (a : ℝ)
    (hz : ∀ x ∈ window a (1/5), x 0/x 1 = 1/5 → A.val x = 0) (ha : a ≤ 1/5) :
    Wedge.ratio.face P.M (localize (P.measured C A)) (base a) (top (1/5)) 0 (1/5) = 0 := by
  rw [optical_face]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  let x := Wedge.ratio.map (liftFace 0 (1/5) y)
  have hx : x ∈ window a (1/5) := strip_face
    (show (1:ℝ)/5 ∈ Icc (base a 0) (top (1/5) 0) from ⟨ha,le_rfl⟩) hy
  have hv := zero_lt_one.trans_le (window_iff.mp hx).1.1
  have he : x 0/x 1 = 1/5 := by
    apply (div_eq_iff hv.ne').mpr
    simp [x,Wedge.map_zero,Wedge.map_one,RatioBand.width,liftFace]
  change P.M.volumeDensity x * sloped _ (localize (P.measured C A) x) = 0
  rw [localize,Face.measured,hz x hx he,zero_smul,smul_zero,map_zero,mul_zero]

theorem time_split (hz : ∀ x ∈ window a (1/5), x 0/x 1 = 1/5 → A.val x = 0) :
    timeChange P C A a (1/5) + timeChange Q C A a (1/5) =
      timeFlux P Q C A a 2 - timeFlux P Q C A a 1 -
        (P.lower C A a + Q.lower C A a) := by
  rw [h.time_pair C A (show (2:ℝ) ∈ rangeV by constructor <;> norm_num),
    h.time_pair C A (show (1:ℝ) ∈ rangeV by constructor <;> norm_num)]
  have hp := upper_zero C A P a hz h.ordered
  have hq := upper_zero C A Q a hz h.ordered
  unfold timeChange timeNet Wedge.change Face.lower
  rw [show base a 0 = a by rfl,show top (1/5) 0 = 1/5 by rfl,
    show base a 1 = 1 by rfl,show top (1/5) 1 = 2 by rfl,hp,hq]
  ring

end Windows

end Vacuum.Cap.Comparison
