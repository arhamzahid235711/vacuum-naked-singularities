module

public import Vacuum.Exterior.InvariantDisk

/-!
Differential growth on the two closed axial charts
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior

namespace Rotation
open Axial Forward Geometry
open InnerProductSpace

variable {J : ℝ → Jet} {δ z s t : ℝ} {x : Label}

theorem chart_lower (hs : s^2 = 1) (hx : x ∈ side z s) (v : Label) :
    (1+s*z)/2 * ‖v‖ ≤ ‖fderiv ℝ (sky s) x v‖ := by
  refine (mul_le_mul_of_nonneg_right (side_bound hs hx) (norm_nonneg v)).trans ?_
  apply (sq_le_sq₀ (mul_nonneg (w_pos _).le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,norm_sky hs]
  exact mul_le_mul_of_nonneg_left (sup_r2 v) (sq_nonneg _)

theorem chart_upper (hs : s^2 = 1) (v : Label) :
    ‖fderiv ℝ (sky s) x v‖ ≤ 2 * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sky hs,mul_pow]
  have hw := pow_le_pow_left₀ (w_pos x).le (w_le _) 2
  rw [one_pow] at hw
  refine (mul_le_of_le_one_left (by unfold r2; positivity) hw).trans ?_
  nlinarith [r2_sup v]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Label → End E}
  {b : Label → Label} (S : Travel b L)

def onSky (S : Travel b L) (s : ℝ) (w : ℝ × Label) := sky s (S.x w.1 w.2)

theorem variation_initial (s : ℝ) (x v : Label) :
    variation (onSky S s) x v 0 = fderiv ℝ (sky s) x v := by
  simp only [variation,onSky,S.start]

theorem variation_time (s : ℝ) (x v : Label) (ht : 0 ≤ t)
    (hb : ContDiff ℝ (2:ℕ) b) :
    variation (onSky S s) x v t =
      fderiv ℝ (sky s) (S.x t x) (fderiv ℝ (S.x t) x v) := by
  have hd := regular (q := id) (n := 1) hb contDiff_id S.start S.path ht
  have h := fderiv_comp x ((sky_smooth 1 s).differentiable one_ne_zero (S.x t x))
    (hd.differentiable (by simp) x)
  exact DFunLike.congr_fun h v


/-- No independent variational equation is assumed. The constant is
chosen from the profile and the chart, before the propagator or time. -/
theorem chart_growth (hp : Profile J δ z) (hs : s^2 = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (b : Label → Label) (L : Label → End E) (S : Travel b L),
      ContDiff ℝ (3:ℕ) b → b = drift s J →
      ∀ t, 0 ≤ t → ∀ x ∈ side z s,
        ‖fderiv ℝ (S.x t) x‖ ≤ B*Real.exp (4*δ*t) := by
  obtain ⟨C,hC,h⟩ := distortion (X := Label) hp
  have hε := pole_margin hp.middle hs
  have hC' := zero_lt_one.trans_le hC
  let a := (1+s*z)/2
  have ha : 0 < a := half_pos hε
  refine ⟨2*C / a,by positivity,fun b L S hb he t ht x hx => ?_⟩
  have hb' : ContDiff ℝ (2:ℕ) b := hb.of_le (by norm_num)
  have h₁ := squared (q := id) (n := 1) hb' contDiff_id S.start S.path
  have h₂ (t : ℝ) (ht : 0 < t) (x : Label) : ContDiffAt ℝ 2 (onSky S s) (t,x) := by
    have hh := joint (q := id) (n := 2) hb contDiff_id S.start S.path (z := (t,x)) ht
    exact ((sky_smooth _ s).contDiffAt.comp (t,x) hh).of_le (by simp)
  have h₃ : ContDiff ℝ 1 (fun w : ℝ × Label => onSky S s (w.1^2,w.2)) :=
    ((sky_smooth _ s).comp h₁).of_le (by simp)
  have hg := h (onSky S s) h₃ h₂ (fun _ h y => sky_velocity S hs he y h)
    (fun _ _ => unit_sky hs _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv := hg x v t ht
  rw [variation_time S s x v ht hb',variation_initial] at hv
  have h₄ := mul_le_mul_of_nonneg_left (chart_upper (x := x) hs v)
    (by positivity : 0 ≤ C * Real.exp (4*δ*t))
  have h₅ := (chart_lower hs (invariant S hs hp he _ ht hx) (fderiv ℝ (S.x t) x v)).trans
    (hv.trans h₄)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha]
  unfold a
  linarith only [h₅]


end Rotation
end Vacuum.Exterior
