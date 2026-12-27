module

public import Vacuum.Exterior.AffineClock

/-!
# The outgoing initial values of a compatible front
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Sheet
open Vacuum.Exterior.ODE

/-- For a symmetric positive g the coordinate contraction is the
trace of the mixed endomorphism. -/
theorem contract_trace {g : Screen} (hg : g.PosDef) (H : Screen) :
    (g⁻¹ * H).trace = ∑ i, ∑ j, g⁻¹ i j * H i j := by
  have hi : g⁻¹ 1 0 = g⁻¹ 0 1 := by
    have ht : g⁻¹.transpose = g⁻¹ := by rw [Matrix.transpose_nonsing_inv,trans _ hg]
    exact congrArg (fun G : Screen => G 0 1) ht
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,hi]
  ring

namespace Clock

variable (c : Clock) {A : Front} {H : ℝ → Angular.Two}

def closeProfile (A : Front) (H : ℝ → Angular.Two) (x : Label) (t : ℝ) :=
  if t = 0 then A.h x else H t x

theorem continuous_profile (hf : A.frozen c.a c.κ H) (x : Label) :
    ContinuousOn (closeProfile A H x) (Icc 0 c.a) := by
  intro t ht
  rcases ht.1.eq_or_lt with e|h
  · subst t
    rw [continuousWithinAt_iff_continuous_left'_right']
    constructor
    · have he : Icc (0:ℝ) c.a ∩ Iio 0 = ∅ := by
        exact eq_empty_of_forall_notMem fun _ hv => hv.2.not_ge hv.1.1
      simp [he,ContinuousWithinAt]
    · suffices h0 : ContinuousWithinAt (closeProfile A H x) (Ioi 0) 0 from h0.mono inter_subset_right
      rw [ContinuousWithinAt,show closeProfile A H x 0 = A.h x by simp [closeProfile]]
      apply (hf.2 x).1.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (ite_eq_right (show y ≠ 0 from ne_of_gt hy)).symm
  · have hd := ((hf.2 x).2 t ⟨h,ht.2⟩).2.2.continuousWithinAt
    have he : ContinuousWithinAt (closeProfile A H x) (Ioc 0 c.a) t :=
      hd.congr (fun _ hp => ite_eq_right hp.1.ne') (ite_eq_right h.ne')
    exact he.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi 0,Ioi_mem_nhds h, fun _ hy => ⟨hy.1,hy.2.2⟩⟩)

def profile (hf : A.frozen c.a c.κ H) (x : Label) : ODE.Path c.a Screen :=
  ⟨_,continuousOn_iff_continuous_domRestrict.mp (c.continuous_profile hf x)⟩

theorem original (hf : A.frozen c.a c.κ H) (x : Label) {v : ℝ} (hv : v ∈ Ioc 0 c.a) :
    c.profile hf x ⟨v,hv.1.le,hv.2⟩ = H v x := ite_eq_right hv.1.ne'

theorem trace_free (ha : A.compatible c.κ) (hf : A.frozen c.a c.κ H)
    {x : Label} (hg : (A.g x).PosDef) (t : Icc (0:ℝ) c.a) :
    ((A.g x)⁻¹ * c.profile hf x t).trace = 0 := by
  rw [contract_trace hg]
  rcases t.2.1.eq_or_lt with he|ht
  · have hp : c.profile hf x t = A.h x := ite_eq_left he.symm
    rw [hp]
    exact (ha x).2.2.2.2.2
  · rw [c.original hf x (show (t:ℝ) ∈ Ioc 0 c.a from ⟨ht,t.2.2⟩)]
    exact ((hf.2 x).2 t ⟨ht,t.2.2⟩).2.1


structure SmallProfile (A : Front) (H : ℝ → Angular.Two) (x : Label) (B : ℝ) : Prop where
  front : A.compatible c.κ
  frozen : A.frozen c.a c.κ H
  metric : (A.g x).PosDef
  start : A.C x ∈ Icc (1:ℝ) 3
  short : c.length ≤ 1
  height : 0 ≤ B
  power : ∀ v ∈ Ioc 0 c.a, ‖H v x * (A.g x)⁻¹‖ ≤ B * v ^ (-(1:ℝ)/1000)
  small : (1 + distortion (A.g x)) * (c.length + c.integralBound B) ≤ 1/8

def M (hf : A.frozen c.a c.κ H) (x : Label) := c.matrix (c.profile hf x) (A.g x)

namespace SmallProfile
variable {c} {x : Label} {B : ℝ} (P : c.SmallProfile A H x B)
include P

theorem regime : Regime c.length_pos.le (c.M P.frozen x) (A.g x) (A.C x) := by
  refine c.solve P.metric P.start P.short P.height ?_
    (c.trace_free P.front P.frozen P.metric) P.small
  intro v hv
  rw [c.original P.frozen x (show (v:ℝ) ∈ Ioc 0 c.a from ⟨hv,v.2.2⟩)]
  exact P.power _ ⟨hv,v.2.2⟩

theorem uniqueness (G : ℝ → Screen) (θ : ℝ → ℝ)
    (hE : Equations c.length_pos.le (c.M P.frozen x) (A.g x) (A.C x) G θ)
    {t : ℝ} (ht : t ∈ Icc 0 c.length) :
    G t = cut c.length_pos.le (c.M P.frozen x) (A.g x) (A.C x) t ∧
    θ t = expansion c.length_pos.le (c.M P.frozen x) (A.g x) (A.C x) t :=
  hE.unique P.regime t ht

end SmallProfile

def metric (hf : A.frozen c.a c.κ H) (v : ℝ) (x : Label) :=
  cut c.length_pos.le (c.M hf x) (A.g x) (A.C x) (c.y v)

def theta (hf : A.frozen c.a c.κ H) (v : ℝ) (x : Label) :=
  expansion c.length_pos.le (c.M hf x) (A.g x) (A.C x) (c.y v)


namespace SmallProfile
variable {c} {x : Label} {B : ℝ} (P : c.SmallProfile A H x B)
include P

theorem initial_values : c.metric P.frozen 0 x = A.g x ∧ c.theta P.frozen 0 x = A.C x := by
  rw [Clock.metric,theta,c.zero]
  exact ⟨P.regime.exists_cut.start,P.regime.exists_cut.value⟩

theorem positive (v : ℝ) :
    (c.metric P.frozen v x).PosDef ∧ 0 < c.theta P.frozen v x :=
  ⟨P.regime.cut_pos _, P.regime.expansion_pos _⟩

theorem identification {v : ℝ} (hv : v ∈ Ioc 0 c.a) :
    lift c.length_pos.le (c.M P.frozen x) (c.y v) = H v x * (A.g x)⁻¹ := by
  rw [M,c.at_y (show v ∈ Icc 0 c.a from ⟨hv.1.le,hv.2⟩), c.original _ _ hv]

theorem metric_equation {v : ℝ} (hv : v ∈ Ioc 0 c.a) :
    let G := c.metric P.frozen v x
    let θ := c.theta P.frozen v x
    HasDerivWithinAt (fun t => c.metric P.frozen t x)
      (v^(-2*c.κ) • (θ • G + (2:ℝ) • sym (H v x * (A.g x)⁻¹ * G)))
      (Icc 0 c.a) v := by
  have hf := P.regime.metric_eq (c.image (show v ∈ Icc 0 c.a from ⟨hv.1.le,hv.2⟩))
  rw [P.identification hv] at hf
  exact hf.scomp v (c.deriv hv.1).hasDerivWithinAt c.image

theorem focusing {v : ℝ} (hv : v ∈ Ioc 0 c.a) :
    let G := c.metric P.frozen v x
    let θ := c.theta P.frozen v x
    HasDerivWithinAt (fun t => c.theta P.frozen t x)
      (v^(-2*c.κ) * (-θ^2/2 - cost (H v x * (A.g x)⁻¹) G)) (Icc 0 c.a) v := by
  have hf := P.regime.expansion_eq (c.image (show v ∈ Icc 0 c.a from ⟨hv.1.le,hv.2⟩))
  rw [P.identification hv] at hf
  exact hf.scomp v (c.deriv hv.1).hasDerivWithinAt c.image

theorem initial_shear :
    HasDerivWithinAt
      (cut c.length_pos.le (c.M P.frozen x) (A.g x) (A.C x))
      (A.C x • A.g x + (2:ℝ) • A.h x) (Icc 0 c.length) 0 := by
  have he := P.regime.metric_eq (show (0:ℝ) ∈ Icc 0 c.length from ⟨le_rfl,c.length_pos.le⟩)
  have hi : lift c.length_pos.le (c.M P.frozen x) 0 = A.h x * (A.g x)⁻¹ := by
    have h0 := c.at_y (H := c.profile P.frozen x) (g := A.g x)
      (t := 0) ⟨le_rfl,c.positive.le⟩
    rw [c.zero,show c.profile P.frozen x ⟨0,le_rfl,c.positive.le⟩ = A.h x from
      ite_eq_left rfl] at h0
    exact h0
  have hid : sym (A.h x) = A.h x := by
    rw [sym,(P.front x).2.2.2.2.1,← two_smul ℝ (A.h x),smul_smul]
    norm_num
  rw [P.regime.exists_cut.start,P.regime.exists_cut.value,hi,mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr P.metric.det_pos.ne'),mul_one,hid] at he
  exact he


theorem terminal : HasDerivWithinAt (fun t => c.metric P.frozen t x)
    (c.a^(-2*c.κ) • (c.theta P.frozen c.a x • c.metric P.frozen c.a x))
    (Icc 0 c.a) c.a := by
  have hz : H c.a x = 0 := by rw [P.frozen.1]; rfl
  simpa only [hz,zero_mul,sym,Matrix.transpose_zero,add_zero,smul_zero] using
    (P.metric_equation (show c.a ∈ Ioc 0 c.a from ⟨c.positive,le_rfl⟩))

end SmallProfile

theorem read_back {G m U : Screen} {z θ : ℝ} (hg : G.PosDef)
    (ht : m.trace = 0) (hz : 0 < z)
    (hU : U = z • (θ • G + (2:ℝ) • sym (m * G))) :
    let X := (2*z)⁻¹ • U
    (G⁻¹ * X).trace = θ ∧ X - (θ/2) • G = sym (m*G) := by
  have he : (2*z)⁻¹ • U = (θ/2) • G + sym (m*G) := by
    rw [hU,smul_smul,smul_add,smul_smul,smul_smul]
    rw [show (2*z)⁻¹*z*θ = θ/2 by field_simp,show (2*z)⁻¹*z*2 = 1 by field_simp,
      one_smul]
  dsimp only
  rw [he,add_sub_cancel_left,mul_add,Matrix.mul_smul,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),Matrix.trace_add,Matrix.trace_smul]
  have hr := (shear_trace m hg).trans ht
  unfold shear at hr
  rw [hr]
  norm_num

end Clock
end Sheet
end Vacuum.Exterior
