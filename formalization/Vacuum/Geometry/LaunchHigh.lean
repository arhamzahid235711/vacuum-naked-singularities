module

public import Vacuum.Geometry.LaunchTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Closing the initial signed-strip measurements from ordinary
jets of the actual smooth optical metric, frame and marked clocks.
All constants are independent of the repair radius and of the
outer endpoint in the admitted interval. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
  {m n : ℕ} {e c B A : ℝ} {x : Vec}

namespace First

variable (h : First n M E f z c e)
include h

def sample (he : e ≤ 1) (hx : x ∈ first c) : Sample n :=
  ⟨M,E,f,z,c,e,x,h,he,hx⟩

theorem time (x : Vec) (hx : x ∈ first c) : x 1 ≤ 2 :=
  (RatioBand.bounds (h.band.full hx)).1.2

theorem tilt_finite : IntegrableOn (tiltSize m f z) (first c) :=
  ContinuousOn.integrableOn_compact (RatioBand.compact ..) fun _ hx =>
    (h.tilt m hx).continuous.continuousWithinAt

theorem angular_finite (i : Entry) :
    IntegrableOn (angularSum m (connectionField M E i)) (first c) :=
  ContinuousOn.integrableOn_compact (RatioBand.compact ..) fun _ hx =>
    (angular_cont (((h.patch m).entry_domain h.time i).smooth _ hx)).continuousWithinAt

theorem incoming_finite : IntegrableOn (incomingAngular m M E) (first c) :=
  (h.angular_finite .Bbar).fun_add (h.angular_finite .Bm)

end First

structure Charges (n : ℕ) (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) (z : Slopes)
    (c A : ℝ) : Prop where
  mass : annularMass n (-c) (1/5) M E ≤ A
  incoming : (∫ x in first c, incomingAngular n M E x) ≤ A
  boost : (∫ x in first c, tiltSize n f z x) ≤ A
  high : Attains (first c) (geometrySum n M E) A
  outgoing : Attains (first c) (angularSum n (Cbar M E)) A
  low_geom : ∀ᵐ x ∂volume.restrict (first c), geometrySum (low n) M E x ≤ A
  low_tilt : ∀ᵐ x ∂volume.restrict (first c), tiltSize (low n) f z x ≤ A

namespace Charges

variable (h : Charges n M E f z c A) (q : First n M E f z c e)
include h q

theorem high_measurements (hb : A ≤ B^2) :
    highMeasurements n (-c) (1/5) B M E := by
  refine ⟨h.mass.trans hb,?_,h.high.mono hb,h.outgoing.mono hb⟩
  apply le_trans _ (h.incoming.trans hb)
  apply integral_mono_ae (q.angular_finite .Bm) q.incoming_finite
  exact Eventually.of_forall fun _ => le_add_of_nonneg_left (angularSum_nonneg ..)

theorem steps (hb : A ≤ B^2) (hs : B^2 ≤ 1) :
    StepBudget n M E f z (first c) B B :=
  ⟨⟨q.patch n,q.time,q.vacuum,q.fixed,hs,(q.patch n).curvature_finite,h.mass.trans hb,
     h.low_geom.mono fun _ hx => hx.trans hb,h.high.mono hb⟩,
   fun _ hx => (q.patch (n+1)).reserve hx,fun _ hx => q.tilt (n+1) hx,
   h.low_tilt.mono fun _ hx => hx.trans hb,h.boost.trans hb,h.incoming.trans hb⟩

end Charges

theorem first_charges (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M E f z c e}, First n M E f z c e → e ≤ 1 →
      Charges n M E f z c (K*e^2) := by
  have hh : n+2 ≤ n+3 := by omega
  have hl := low_le n
  obtain ⟨W,hW,hw⟩ := square_price hh
  obtain ⟨G,hG,hg⟩ := OffFront.geometry hh
  obtain ⟨L,hL,hl'⟩ := OffFront.geometry (m:=low n) (n:=n+3) (by omega)
  obtain ⟨T,hT,ht⟩ := Sample.tilt_price (m:=n) (n:=n) (by omega)
  obtain ⟨Z,hZ,hz⟩ := Sample.tilt_price (m:=low n) (n:=n) (by omega)
  obtain ⟨U,hU,hu⟩ := Sample.angular (m:=n) (n:=n) (by omega)
  obtain ⟨Y,hY,hy⟩ := Trial.angular_price hh .Cbar
  let V := volume.real RatioBand.full
  let D := volume.real chartLabels
  have hv : 0 ≤ V := measureReal_nonneg
  have hd : 0 ≤ D := measureReal_nonneg
  have hc := unitWeight_nonneg
  let K := unitWeight*W + U*V + T*V + G*D + Y*D + L + Z
  have ha : 0 ≤ unitWeight*W := by positivity
  have hb : 0 ≤ U*V := by positivity
  have hj : 0 ≤ T*V := by positivity
  have hk : 0 ≤ G*D := by positivity
  have hy' : 0 ≤ Y*D := by positivity
  refine ⟨K,by unfold K; positivity,?_⟩
  intro M E f z c e q he
  have hs := q.band.full
  have hi := (q.patch n).compact
  have hle {J : ℝ} (hj : J ≤ K) : J*e^2 ≤ K*e^2 :=
    mul_le_mul_of_nonneg_right hj (sq_nonneg _)
  have hmul {J B : ℝ} (hj : J*B ≤ K) : J*e^2*B ≤ K*e^2 := by
    rw [mul_right_comm]
    exact hle hj
  have h₁ : unitWeight*W ≤ K := by unfold K; linarith only [hb,hj,hk,hy',hL,hZ]
  have h₂ : U*V ≤ K := by unfold K; linarith only [ha,hj,hk,hy',hL,hZ]
  have h₃ : T*V ≤ K := by unfold K; linarith only [ha,hb,hk,hy',hL,hZ]
  have h₄ : G*D ≤ K := by unfold K; linarith only [ha,hb,hj,hy',hL,hZ]
  have h₅ : Y*D ≤ K := by unfold K; linarith only [ha,hb,hj,hk,hL,hZ]
  have h₆ : L ≤ K := by unfold K; linarith only [ha,hb,hj,hk,hy',hZ]
  have h₇ : Z ≤ K := by unfold K; linarith only [ha,hb,hj,hk,hy',hL]
  constructor
  · refine (volume_singular hs hi (show 0 ≤ W*e^2 by positivity)
      (q.patch n).curvature_finite ?_).trans ?_
    · intro x hx hx'
      apply (curvature_upper (RatioBand.annulus (hs hx) hx')).trans
      exact mul_le_mul_of_nonneg_left (hw (q.sample he hx).trial) (mag_nonneg ..)
    rw [← mul_assoc]
    exact hle h₁
  · exact (volume_const hs hi (show 0 ≤ U*e^2 by positivity)
      q.incoming_finite (fun _ hx _ => hu (q.sample he hx))).trans (hmul h₂)
  · exact (volume_const hs hi (show 0 ≤ T*e^2 by positivity)
      q.tilt_finite (fun _ hx _ => ht (q.sample he hx))).trans (hmul h₃)
  · exact (attained_const hs hi.measurableSet (show 0 ≤ G*e^2 by positivity)
      (fun _ hx hx' => hg (q.off he hx hx'))).mono (hmul h₄)
  · exact (attained_const (F:=angularSum n (Cbar M E)) hs hi.measurableSet
      (show 0 ≤ Y*e^2 by positivity)
      (fun _ hx _ => hy (q.sample he hx).trial)).mono (hmul h₅)
  · exact (off_ae _ hi.measurableSet).mono fun _ hx =>
      (hl' (q.off he hx.1 hx.2)).trans (hle h₆)
  exact (off_ae _ hi.measurableSet).mono fun _ hx =>
    (hz (q.sample he hx.1)).trans (hle h₇)

theorem first_measurements (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M E f z c e B}, First n M E f z c e → C*e ≤ B → B ≤ 1 →
      highMeasurements n (-c) (1/5) B M E ∧
      StepBudget n M E f z (first c) B B := by
  obtain ⟨K,hK,hk⟩ := first_charges n
  refine ⟨1+K,by positivity,?_⟩
  intro M E f z c e B q hB hs
  have he := q.nonneg
  have hh : e ≤ B := (le_mul_of_one_le_left he (show 1 ≤ 1+K by linarith)).trans hB
  have hp : 0 ≤ (1+K)*e := by positivity
  have ht : K*e^2 ≤ B^2 := by
    apply le_trans _ (pow_le_pow_left₀ hp hB 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg K]) (sq_nonneg _)
  have hr := hk q (hh.trans hs)
  exact ⟨hr.high_measurements q ht,hr.steps q ht (by nlinarith [he.trans hh])⟩

end Vacuum.Geometry.Spin.Spherical.Launch
