module

public import Vacuum.Cap.BaseAtlas
public import Vacuum.Geometry.TraceFields

/-! The matching traces in U1 imply the actual incoming-ray
initialization. Each angular derivative is an ordinary one-sided
trace from the smooth positive band. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory Complex
open scoped Topology ComplexConjugate

variable {f g : Scalar} {P : Face} {L : Line} {i : Slot} {x : Vec} {n : ℕ} {ε : ℝ}

def closedValue (f : Scalar) (x : Vec) := if x 0 = 0 then 0 else f x

def Tied (f : Scalar) := ContinuousOn (closedValue f) working

theorem tied_of_extensions {F G : Scalar} (hf : ContinuousOn F working)
    (hg : ContinuousOn G working) (he : ∀ x ∈ working, x 0 = 0 → F x = G x)
    (hh : ∀ x ∈ working, x 0 ≠ 0 → F x = f x ∧ G x = g x) :
    Tied (f-g) := by
  apply (hf.sub hg).congr
  intro x hx
  by_cases hs : x 0 = 0
  · simp [closedValue,hs,he x hx hs]
  obtain ⟨ha,hb⟩ := hh x hx hs
  simp [closedValue,hs,ha,hb]

theorem Line.eventually_ray (L : Line) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ L.ray :=
  Ioc_mem_nhdsGT L.top_pos

theorem Tied.trace (ht : Tied f) (L : Line) : L.zeroTrace f := by
  have hh : L.point 0 ∈ working :=
    work_iff.mpr ⟨L.scale,⟨le_rfl,L.top_pos.le⟩,L.disk⟩
  have hp : Tendsto L.point (𝓝[>] (0:ℝ)) (𝓝[working] (L.point 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨L.point_continuous.continuousAt.continuousWithinAt,?_⟩
    exact L.eventually_ray.mono fun t hu =>
      work_iff.mpr ⟨L.scale,⟨hu.1.le,hu.2⟩,L.disk⟩
  have hm := (ht _ hh).tendsto.comp hp
  rw [show closedValue f (L.point 0) = 0 from ite_eq_left rfl] at hm
  apply hm.congr'
  exact L.eventually_ray.mono fun _ hu => ite_eq_right hu.1.ne'

theorem Line.zeroTrace.conjugate (h : L.zeroTrace f) :
    L.zeroTrace (fun y => conj (f y)) := by
  have ht := conjCLE.continuous.continuousAt.tendsto.comp h
  simpa [zeroTrace,Function.comp_def] using ht

theorem Line.zeroTrace.agree (h : L.zeroTrace f) (he : ∀ s ∈ L.ray, f (L.point s) = g (L.point s)) :
    L.zeroTrace g :=
  Tendsto.congr' (L.eventually_ray.mono he) h

namespace Face

def observable (P : Face) (t : U1) := t.value P.M P.E - t.value P.N P.F

structure Common (P : Face) : Prop where
  value : ∀ t : U1, Tied (P.observable t)
  trace : ∀ i, Horizontal i → Tied (D (axis i) (P.observable .trace))
  shear : ∀ i, Horizontal i → Tied (D (axis i) (P.observable .shear))

theorem Sample.observable_trace (h : P.Sample n x ε) :
    P.observable .trace =ᶠ[𝓝 x] P.traceN := by
  filter_upwards [h.left.chart.optical.optical_near,h.right.chart.optical.optical_near]
    with y hl hr
  exact congrArg₂ (·-·) hl.scalarN_eq hr.scalarN_eq

theorem observable_outgoing (P : Face) :
    (fun y => conj (P.observable .outgoing y)) = P.traceL := by
  funext y
  simp [observable,U1.value,scalarL_eq,traceL,outgoingPair]

theorem observable_shear (P : Face) :
    (fun y => conj (P.observable .shear y)) = P.outgoing := by
  funext y
  simp [observable,U1.value,shearL_eq,outgoing]

theorem observable_transverse (P : Face) :
    (fun y => (1/2:ℂ)*conj (P.observable .transverse y)) = P.entry .CL := by
  funext y
  simp [observable,U1.value,entry,transverse_entry,mul_sub]

theorem Sample.shear_eq (h : P.Sample n x ε) :
    conj (D (axis i) (P.observable .shear) x) = D (axis i) P.outgoing x := by
  have hf : DifferentiableAt ℝ (P.observable .shear) x := by
    have he : P.observable .shear = fun y => conj (P.outgoing y) := by
      funext y
      rw [← P.observable_shear]
      simp
    rw [he]
    exact cnj_diff ((h.entry_reg .Cbar).differentiableAt one_ne_zero)
  rw [← P.observable_shear, D_cnj hf]

theorem Common.initial (h : P.Common) (L : Line)
    (hs : ∀ s ∈ L.ray, P.Sample n (L.point s) ε) :
    P.InitialTrace L := by
  refine ⟨(h.value .boost).trace L,
    ((h.value .trace).trace L).agree (fun t ht => (hs t ht).observable_trace.eq_of_nhds),?_,
    fun j => (h.value (.screen j)).trace L,fun j => (h.value (.shift j)).trace L,
    (h.value .long).trace L,(h.value .spin).trace L,?_,?_,?_,?_⟩
  · exact fun i hi => ((h.trace i hi).trace L).agree
      (fun t ht => D_congr (hs t ht).observable_trace _)
  · rw [← P.observable_outgoing]
    exact ((h.value .outgoing).trace L).conjugate
  · rw [← P.observable_shear]
    exact ((h.value .shear).trace L).conjugate
  · exact fun i hi => ((h.shear i hi).trace L).conjugate.agree
      (fun t ht => (hs t ht).shear_eq)
  · rw [← P.observable_transverse]
    have ht := Tendsto.const_mul (1/2:ℂ) ((h.value .transverse).trace L).conjugate
    rw [mul_zero] at ht
    exact ht

end Face

end Vacuum.Cap.Comparison
