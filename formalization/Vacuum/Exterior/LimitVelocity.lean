module

public import Vacuum.Exterior.NormalizedStrain

/-!
Passage of axial form to a common first-order limit
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

namespace Sample
open Latitude.Slice Incoming
variable {O : Orders} {J : Options O} {i : Prescription} {C : ℝ}

def sign (j : Bool) : ℝ := if j then 1 else -1
theorem square (j : Bool) : (sign j)^2 = 1 := by cases j <;> norm_num [sign]

variable (a : Sample J i C)

def V := (velocity a.input).choose
theorem flow : Velocity a.V := (velocity a.input).choose_spec.1
theorem as_drift (j : Bool) : a.I.trace.b (pole j) = drift (sign j) a.V := by
  cases j
  · exact (velocity a.input).choose_spec.2.2.1
  exact (velocity a.input).choose_spec.2.1

theorem labels {q : Zonal.Sky} {X : Zonal.Axial} (h : a.I.trace.represents q X)
    {x : ℝ} (hx : |x| < 1) : P a.V x = -X.P (-x) ∧ (a.V x).h = X.b (-x) :=
  (velocity a.input).choose_spec.2.2.2 q X h x hx

def ρ (x : ℝ) := Real.sqrt (polarSquare x)
theorem radius {x : ℝ} (hx : |x| < 1) : 0 < ρ x := Real.sqrt_pos.mpr (polar_pos hx)
theorem degree {x : ℝ} (hx : |x| < 1) : lat 1 (diameter (ρ x)) = x := by
  simpa only [one_mul,ρ,atRadius] using radius_at (s := 1) (by norm_num) hx

def readJet (b : Angular.One) (x : ℝ) : Jet :=
  ⟨-b (diameter (ρ x)) 0 / ρ x,b (diameter (ρ x)) 1 / ρ x,0,0⟩

theorem evaluate {x : ℝ} (hx : |x| < 1) :
    (readJet (a.B true) x).p = a.ε⁻¹ * (a.V x).p ∧
    (readJet (a.B true) x).h = a.ε⁻¹ * (a.V x).h := by
  simp only [readJet,B,a.as_drift,Pi.smul_apply,smul_eq_mul,sign,ite_true,drift,degree hx]
  have hr := (radius hx).ne'
  simp [diameter]
  constructor <;> field_simp

theorem representation (j : Bool) {y : Label} (hy : y ≠ 0) :
    a.B j y = drift (sign j) (readJet (a.B true)) y := by
  have hd := a.evaluate (latitude_strict hy (square j))
  change (a.ε⁻¹ • a.I.trace.b (pole j)) y = _
  rw [a.as_drift]
  ext k
  fin_cases k <;> simp [drift,hd.1,hd.2] <;> ring

variable {l : Filter (Sample J i C)} [l.NeBot]

namespace Cluster
variable (z : Cluster l)
include z

theorem axial (j : Bool) {y : Label} (hy : y ≠ 0) :
    z.B j y = drift (sign j) (readJet (z.B true)) y := by
  have hf : Continuous (fun b : Angular.One => drift (sign j) (readJet b) y) := by
    simp only [drift,readJet]
    rw [continuous_pi_iff]
    intro k
    fin_cases k <;> simp <;> fun_prop
  have ht : Tendsto (fun a => a.B true) l (𝓝 (z.B true)) :=
    tendsto_pi_nhds.mpr (z.shift true)
  refine tendsto_nhds_unique (z.shift j y) ((hf.continuousAt.tendsto.comp ht).congr' ?_)
  exact Eventually.of_forall fun d => (d.representation j hy).symm

theorem full :
    ∃ W, Velocity W ∧ ∀ j, z.B j = drift (sign j) W := by
  obtain ⟨W,hW,hn,hs,_⟩ := Latitude.sky_velocity (V := readJet (z.B true))
    ((z.smooth_B true).of_le (by norm_num)) ((z.smooth_B false).of_le (by norm_num))
    (fun _ hy => z.axial true hy) (fun _ hy => z.axial false hy)
  exact ⟨W,hW,by intro j;cases j;exact hs;exact hn⟩


def W := z.full.choose
theorem velocity : Velocity z.W := z.full.choose_spec.1
theorem as_drift (j : Bool) : z.B j = drift (sign j) z.W := z.full.choose_spec.2 j

theorem derivative {x : ℝ} (hx : |x| < 1) : HasDerivAt (P z.W) (-4*z.k) x := by
  have hd := (z.smooth_B true).differentiable (by norm_num) (diameter (ρ x))
  have hl := congrFun (z.linear true) (diameter (ρ x))
  rw [z.as_drift] at hd hl
  rw [z.velocity.round_div (square true) _ hd,
    show sign true = 1 by rfl,degree hx] at hl
  rw [← hl]
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  have hp := (z.velocity.hp _ (abs_le.mp hx.le)).hasDerivAt (Icc_mem_nhds ha hb)
  convert! (radius_deriv x).fun_mul hp using 1
  unfold div lap
  ring

theorem affine {x : ℝ} (hx : x ∈ Ioc (-1:ℝ) 1) :
    P z.W x = -4*z.k*(x+1) := by
  have hc : ContinuousOn (P z.W) (Icc (-1) x) :=
    (show ContinuousOn R _ by unfold R;fun_prop).mul fun t ht =>
      (z.velocity.hp t ⟨ht.1,ht.2.trans hx.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right hx.2)
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope (P z.W) (fun _ => -4*z.k) hx.1 hc
    (fun _ ht => z.derivative (abs_lt.mpr ⟨ht.1,ht.2.trans_le hx.2⟩))
  rw [eq_div_iff (sub_ne_zero.mpr hx.1.ne')] at he
  simpa [P,R] using he.symm

theorem zero : z.k = 0 := by
  have h := z.affine (x := 1) ⟨by norm_num,le_rfl⟩
  norm_num [P,R] at h
  linarith

theorem meridian {x : ℝ} (hx : |x| < 1) : (z.W x).p = 0 := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  have h := z.affine (x := x) ⟨ha,hb.le⟩
  rw [P,z.zero,mul_zero,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Zonal.radius_pos (abs_lt.mp hx)).ne'

theorem rotation (j : Bool) (y : Label) :
    z.B j y = (z.W (lat (sign j) y)).h • Instability.rotate y := by
  rw [z.as_drift]
  by_cases hy : y = 0
  · subst y
    ext k;fin_cases k <;> simp [drift,Instability.rotate]
  have hp := z.meridian (latitude_strict hy (square j))
  ext k
  fin_cases k <;> simp [drift,hp,Instability.rotate]

end Cluster
end Sample
end Latitude
end Vacuum.Exterior
