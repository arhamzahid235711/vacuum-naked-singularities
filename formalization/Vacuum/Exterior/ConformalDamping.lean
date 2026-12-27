module

public import Vacuum.Exterior.ConformalLabels

/-!
Physical damping from the prescribed curl in conformal labels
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

namespace Conformal
variable {b : Angular.One} {x : Label}

theorem scale_curl (hb : DifferentiableAt ℝ b x) (r : ℝ) :
    roundCurl (r • b) x = r * roundCurl b x := by
  have hd : DifferentiableAt ℝ (r • b) x := hb.const_smul r
  rw [curl_formula hd,curl_formula hb,Change.jac_eq hd,Change.jac_eq hb,
    fderiv_const_smul hb,map_smul]
  simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem twist_scale (S : Seed) (r : ℝ) :
    S.twist r = (S.d*r) • drift 1 (seedJet S 1 0) := by
  rw [twist_drift]
  ext y k
  fin_cases k <;> simp [seedJet,drift] <;> ring

theorem prescribed (a : Data J C) (x : Label) :
    roundCurl (U a) x = roundCurl (drift 1 (seedJet J.S 1 0)) x := by
  have hk : (↑J.K : WithTop ℕ∞) ≠ 0 := by
    have := reserve J
    exact_mod_cast (by omega : J.K ≠ 0)
  have hd := ((facts a).1.2 north x).2.2.differentiableAt hk
  rw [U,scale_curl hd,(facts a).2.2.2,twist_scale,
    scale_curl ((drift_regular _ _ _ _ 1).differentiable one_ne_zero _),
    ← mul_assoc,show J.S.d*a.e = a.ε from rfl,inv_mul_cancel₀ a.positive.ne',one_mul]

def onJet (x : Label) (p : Label × (Label →L[ℝ] Label)) :=
  Change.mat p.2 0 1 - Change.mat p.2 1 0 -
      w x * (x 0*p.1 1 - x 1*p.1 0)

theorem regular (x : Label) : Continuous (onJet x) := by
  have hc (i j : Fin 2) :
      Continuous (fun p : Label × (Label →L[ℝ] Label) => Change.mat p.2 i j) :=
    (Sheet.entry i j).continuous.comp (Change.mat.continuous.comp continuous_snd)
  exact ((hc 0 1).sub (hc 1 0)).sub (by fun_prop)

theorem formula (h : DifferentiableAt ℝ b x) : roundCurl b x = onJet x (b x,fderiv ℝ b x) := by
  rw [curl_formula h,Change.jac_eq h];rfl

variable {l : Filter (Data J C)} [l.NeBot] (z : Cluster l)
include z

theorem curl (x : Label) :
    roundCurl (z.B true) x = roundCurl (drift 1 (seedJet J.S 1 0)) x := by
  have hj := jets z x
  rw [formula hj.here]
  refine tendsto_nhds_unique ((regular x).continuousAt.tendsto.comp (hj.val.prodMk_nhds hj.der))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hj.there] with d hd
  exact (prescribed d x).symm.trans (formula hd)

theorem height {x : ℝ} (hx : |x| < 1) :
    lap x (z.W x).h (z.W x).dh =
      lap x (seedJet J.S 1 0 x).h (seedJet J.S 1 0 x).dh := by
  have h := curl z (diameter (ρ x))
  have hd := (z.smooth_B true).differentiable (by norm_num) (diameter (ρ x))
  rw [z.as_drift,show sign true = 1 from rfl] at hd h
  rw [z.velocity.curl (by norm_num) _ hd,(seed_velocity _ _ _).curl (by norm_num) _
    ((drift_regular _ _ _ _ 1).differentiable one_ne_zero _),degree hx] at h
  exact mul_left_cancel₀ (by norm_num : (-1:ℝ) ≠ 0) h

theorem recovery : ∀ t, |t| < 1 → (z.W t).h = -Zonal.beta J.S.a t := by
  let f (t : ℝ) := R t * ((z.W t).h - (seedJet J.S 1 0 t).h)
  have hc : ContinuousOn f Zonal.heights :=
    Zonal.radius_cont.mul ((show ContinuousOn (fun t => (z.W t).h) Zonal.heights from
      fun t ht => (z.velocity.hh t ht).continuousWithinAt).sub fun t ht =>
        ((seed_velocity J.S 1 0).hh t ht).continuousWithinAt)
  have hd : ∀ x ∈ Zonal.strip, HasDerivAt f 0 x := by
    intro x hx
    have hi := Ioo_subset_Icc_self hx
    have hn := Icc_mem_nhds hx.1 hx.2
    have hp := (z.velocity.hh x hi).hasDerivAt hn
    have hq := ((seed_velocity J.S 1 0).hh x hi).hasDerivAt hn
    convert! (radius_deriv x).fun_mul (hp.fun_sub hq) using 1
    have he := height z (abs_lt.mpr hx)
    unfold lap at he
    linarith
  intro t ht
  have hz := Zonal.zero_flux hc (by norm_num [f,R]) hd t (abs_le.mp ht.le)
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Zonal.radius_pos (abs_lt.mp ht)).ne')
  simpa [seedJet] using ha

omit z [l.NeBot] in
/-- No assumed axiality of the conformal chart is needed. -/
theorem damping (J : Options O) (C : ℝ) :
    ∀ᶠ a : Data J C in comap e (𝓝[>] (0:ℝ)), a.Uniform :=
  uniform_defect fun _ z => ⟨0,fun t ht => by rw [recovery z t ht,zero_sub]⟩

end Conformal
end Sample
end Latitude
end Vacuum.Exterior
