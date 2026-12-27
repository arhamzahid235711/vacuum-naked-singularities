module

public import Vacuum.Cap.CoordinateLaw
public import Vacuum.Geometry.PrimitiveAverage

/-! Analysis along a positive incoming generator. The limiting data
are right traces. Values assigned to a derivative on the seam itself
do not occur in any hypothesis. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Primitive Filter Set MeasureTheory Complex
open scoped Topology

structure Line where
  v : ℝ
  z : Point
  scale : v ∈ Icc (1:ℝ) 2
  disk : z ∈ Round.disk

namespace Line

variable (L : Line)

def point (u : ℝ) := place u L.v L.z
def top := L.v/5
def ray := Ioc 0 L.top
def segment := Icc 0 L.top
def regular (f : Scalar) := ∀ t ∈ L.ray, ContDiffAt ℝ 1 f (L.point t)
def zeroTrace (f : Scalar) := Tendsto (f ∘ L.point) (𝓝[>] 0) (𝓝 0)
def integrate (U : Vec → ℝ) := ∫ t in L.segment, U (L.point t)
def finite (U : Vec → ℝ) := IntegrableOn (U ∘ L.point) L.segment

theorem length : 1/5 ≤ L.top ∧ L.top ≤ 2/5 := by
  unfold top
  constructor <;> linarith [L.scale.1,L.scale.2]

theorem top_pos : 0 < L.top := lt_of_lt_of_le (by norm_num) L.length.1
theorem top_small : L.top ≤ 1 := L.length.2.trans (by norm_num)

theorem annular {u : ℝ} (hu : u ∈ L.ray) : Annular (L.point u) := by
  have hv : 0 < L.v := zero_lt_one.trans_le L.scale.1
  have ht : 0 < u/L.v := div_pos hu.1 hv
  have hb : u/L.v ≤ 1/3 := by
    apply (div_le_iff₀ hv).mpr
    have hm : u ≤ L.v/5 := hu.2
    linarith
  exact ⟨L.scale,ht.ne',hb,show |u/L.v| ≤ 1 from by rw [abs_of_pos ht]; linarith⟩

theorem point_deriv (t : ℝ) : HasDerivAt L.point (axis 0) t := by
  have he : L.point = fun s => L.point 0 + s • axis 0 := by
    funext s i
    fin_cases i <;> simp [point,place]
  rw [he]
  simpa using ((hasDerivAt_id' t).smul_const (axis 0)).const_add (L.point 0)

theorem point_continuous : Continuous L.point :=
  continuous_iff_continuousAt.mpr fun t => (L.point_deriv t).continuousAt

variable {L} {f g : Scalar} {u : ℝ}

theorem regular.curve (h : L.regular f) :
    Curve L.top (f ∘ L.point) (normal f ∘ L.point) := by
  refine ⟨fun t ht => ((h t ht).continuousAt.comp
    L.point_continuous.continuousAt).continuousWithinAt,?_,?_⟩
  · exact fun t ht => ((D_regular (axis 0) (h t ht) (m:=0) (by simp)).continuousAt.comp
      L.point_continuous.continuousAt).continuousWithinAt
  · exact fun t ht => ((h t (Ioo_subset_Ioc_self ht)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t (L.point_deriv t)

theorem regular.close (h : L.regular f) (hz : L.zeroTrace f) :
    let F := Function.update (f ∘ L.point) 0 0
    Curve L.top F (normal f ∘ L.point) ∧ ContinuousOn F L.segment := by
  classical
  intro F
  have hs : L.segment \ {0} = L.ray := by
    ext t
    simp [segment,ray]
  have hc : ContinuousOn F L.segment := by
    rw [show F = Function.update (f ∘ L.point) 0 0 from rfl,continuousOn_update_iff,hs]
    exact ⟨h.curve.field,fun _ => hz.mono_left
      (nhdsWithin_mono _ (fun _ ht => ht.1))⟩
  refine ⟨⟨hc.mono Ioc_subset_Icc_self,h.curve.source,?_⟩,hc⟩
  intro t ht
  apply (h.curve.derivative t ht).congr_of_eventuallyEq
  exact (eventually_ne_nhds ht.1.ne').mono fun _ hh => Function.update_of_ne hh _ _

theorem positive_ae (L : Line) : ∀ᵐ t ∂volume.restrict L.segment, t ∈ L.ray := by
  rw [segment,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioc

theorem aux_integrable {σ : ℝ} (h : L.regular f) :
    AEStronglyMeasurable (energy σ (normal f ∘ L.point)) (volume.restrict L.segment) := by
  rw [segment,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hw : ContinuousOn (fun t : ℝ => t^σ) L.ray :=
    continuousOn_id.rpow_const fun _ ht => .inl ht.1.ne'
  exact (hw.mul (h.curve.source.norm.pow 2)).aestronglyMeasurable measurableSet_Ioc

end Line
end Vacuum.Cap.Comparison
