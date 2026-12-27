module

public import Vacuum.Cap.LineBudget

/-! A fixed v slice of a positive annulus, with Lebesgue measure in u
and the same angular square as the physical elliptic estimates. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory

structure Sheet where
  v : ℝ
  scale : v ∈ Icc (1:ℝ) 2

namespace Sheet

variable (S : Sheet)

def line (z : Point) (hz : z ∈ disk) : Line := ⟨S.v,z,S.scale,hz⟩
def interval := Ioc 0 (S.v/5)
def domain := S.interval ×ˢ disk
def measure : Measure (ℝ × Point) :=
  (volume.restrict S.interval).prod (volume.restrict disk)
def position (p : ℝ × Point) := place p.1 S.v p.2
def finite (U : Vec → ℝ) := Integrable (U ∘ S.position) S.measure
def total (U : Vec → ℝ) := ∫ p, U (S.position p) ∂S.measure
def pair (U V : Vec → ℝ) := S.total U + S.total V
def rays (U : Vec → ℝ) (z : Point) := ∫ u in S.interval, U (place u S.v z)

structure Rows (P : Face) (n : ℕ) (ε : ℝ) : Prop where
  samples : ∀ u ∈ S.interval, P.onDisk n u S.v ε
  trace : ∀ᵐ z ∂volume.restrict disk, ∀ hz, P.InitialTrace (S.line z hz)
  finite : S.finite P.curvature

structure Double (P Q : Face) (n : ℕ) (ε : ℝ) : Prop where
  north : S.Rows P n ε
  south : S.Rows Q n ε
  atlas : ∀ u ∈ S.interval, P.coherent Q u S.v

theorem position_continuous : Continuous S.position := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [position,place] <;> fun_prop

theorem included : ∀ᵐ p ∂S.measure, p ∈ S.domain := by
  rw [measure,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod disk_measurable)

theorem finite_kernel : Integrable (fun p => kernel p.1) S.measure := by
  have : IsFiniteMeasure (volume.restrict disk) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  exact (kernel_finite.restrict (s:=S.interval)).comp_fst _

variable {S} {U V : Vec → ℝ} {P Q : Face} {n : ℕ} {ε : ℝ}

theorem Double.cut (h : S.Double P Q n ε) {u : ℝ} (hu : u ∈ S.interval) :
    P.Cut Q n u S.v ε :=
  ⟨hu,S.scale,h.atlas _ hu,h.north.samples _ hu,h.south.samples _ hu⟩

theorem finite.ray (h : S.finite U) :
    ∀ᵐ z ∂volume.restrict disk, ∀ hz, (S.line z hz).finite U := by
  filter_upwards [Integrable.prod_left_ae h] with z hz
  intro hd
  unfold Line.finite Line.segment IntegrableOn
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hz

theorem finite.total_rays (h : S.finite U) :
    S.total U = ∫ z in disk, S.rays U z :=
  integral_prod_symm _ h

theorem finite.ray_int (h : S.finite U) : IntegrableOn (S.rays U) disk :=
  Integrable.integral_prod_right h

theorem finite.total_cuts (h : S.finite U) :
    S.total U = ∫ u in S.interval, Round.slice u S.v U :=
  integral_prod _ h

theorem finite.cut_int (h : S.finite U) : IntegrableOn (fun u => Round.slice u S.v U)
    S.interval := Integrable.integral_prod_left h

theorem finite.plus (h : S.finite U) (k : S.finite V) : S.finite (fun y => U y + V y) :=
  Integrable.add h k

theorem finite.add (h : S.finite U) (k : S.finite V) :
    S.total (fun y => U y + V y) = S.total U + S.total V := integral_add h k

theorem total_nonneg (S : Sheet) (U : Vec → ℝ) (h : ∀ x, 0 ≤ U x) :
    0 ≤ S.total U := integral_nonneg (fun _ => h _)

theorem rays_eq (U : Vec → ℝ) {z : Point} (hz : z ∈ disk) :
    S.rays U z = (S.line z hz).integrate U := by
  rw [Line.integrate,Line.segment,integral_Icc_eq_integral_Ioc]
  rfl

theorem Rows.along (h : S.Rows P n ε) :
    ∀ᵐ z ∂volume.restrict disk, ∀ hz, P.Along n ε (S.line z hz) := by
  filter_upwards [h.trace,h.finite.ray] with z ht hf
  exact fun hz => ⟨fun t hu => h.samples t hu z hz,ht hz,hf hz⟩

theorem Rows.by_rays (h : S.Rows P n ε) (hu : S.finite U) (hv : S.finite V)
    {c : ℝ} (he : ∀ z (hz : z ∈ disk), let L := S.line z hz
      P.Along n ε L → L.finite U → L.finite V →
        L.integrate U ≤ c * L.integrate V) :
    S.total U ≤ c * S.total V := by
  rw [hu.total_rays,hv.total_rays,← integral_const_mul]
  apply integral_mono_ae hu.ray_int (hv.ray_int.const_mul _)
  filter_upwards [h.along,hu.ray,hv.ray,ae_restrict_mem disk_measurable] with z hh ha hb hz
  rw [rays_eq U hz,rays_eq V hz]
  exact he z hz (hh hz) (ha hz) (hb hz)

end Sheet
end Vacuum.Cap.Comparison
