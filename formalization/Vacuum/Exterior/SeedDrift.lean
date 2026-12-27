module

public import Vacuum.Exterior.MiddleZero

/-!
From the homogeneous round-divergence estimate to the axial flow hypotheses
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

/-- Use x = cos θ. The height in the projected constraint problem is
t = −x. Thus the meridional factor changes sign and its derivative
does not. The cutoff itself is even. -/
def P (J : ℝ → Jet) (x : ℝ) := R x * (J x).p
def div (J : ℝ → Jet) (x : ℝ) := lap x (J x).p (J x).dp

structure Velocity (J : ℝ → Jet) : Prop where
  hp : ∀ x ∈ Icc (-1:ℝ) 1,
    HasDerivWithinAt (fun u => (J u).p) (J x).dp (Icc (-1) 1) x
  hh : ∀ x ∈ Icc (-1:ℝ) 1,
    HasDerivWithinAt (fun u => (J u).h) (J x).dh (Icc (-1) 1) x
  dp : ContinuousOn (fun u => (J u).dp) (Icc (-1) 1)
  dh : ContinuousOn (fun u => (J u).dh) (Icc (-1) 1)

variable {S : Seed} {ε κ β : ℝ} {J : ℝ → Jet}

theorem Velocity.defect (v : Velocity J) (hγ : S.γ ≤ 1/8) (he : 0 < ε)
    (hr : ∀ x, |x| ≤ 1 → |div J x - (ε^2*(S.a x)^2/2 - 4*κ)| ≤ error S ε) :
    Defect S ε κ (P J) (div J) := by
  have hc : ContinuousOn (fun u => (J u).p) (Icc (-1:ℝ) 1) :=
    fun x hx => (v.hp x hx).continuousWithinAt
  refine ⟨hγ,he,(show ContinuousOn R _ by unfold R;fun_prop).mul hc,
    by norm_num [P,R],by norm_num [P,R],?_,hr⟩
  intro x hx
  have ha := (v.hp x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  convert! (radius_deriv x).fun_mul ha using 1
  unfold div lap
  ring

theorem Defect.profile (h : Defect S ε κ (P J) (div J)) (v : Velocity J)
    (hγ : S.γ^2 ≤ β/8) :
    ∃ z, |z| ≤ 1/13 ∧ Profile J (β*ε^2/4) z := by
  obtain ⟨z,hz,hzero⟩ := h.root
  have hz' := abs_lt.mpr hz
  have hz₁ : |z| < 1 := by linarith [width_pos S]
  have hβ : 0 < β := by linarith [sq_pos_of_pos S.angle.1]
  have he := h.nonzero
  refine ⟨z,h.root_distance hz' hzero,by positivity,hz₁,?_,v.hp,v.hh,v.dp,v.dh⟩
  have hR : 0 < R z := Zonal.radius_pos (abs_lt.mp hz₁)
  have hp : (J z).p = 0 := (mul_eq_zero.mp hzero).resolve_left hR.ne'
  intro x hx
  refine ⟨abs_le.mpr hx,hz₁,by rintro rfl; exact hp,?_,?_⟩
  · intro hn
    rcases (abs_le.mpr hx).eq_or_lt with hh|hh
    · have hu := h.polar hh
      unfold div lap R at hu
      have hw : x^2 = 1 := by rw [← sq_abs,hh,one_pow]
      rw [hw,sub_self,zero_mul] at hu
      rcases sq_eq_one_iff.mp hw with rfl|rfl
      · exact mul_pos (by linarith [(abs_lt.mp hz₁).2]) (by linarith)
      exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.mp hz₁).1]) (by linarith)
    have ha := h.root_sign hz' hzero hh hn
    unfold P at ha
    rw [mul_left_comm] at ha
    exact pos_of_mul_pos_right ha (Zonal.radius_pos (abs_lt.mp hh)).le
  rintro rfl
  have hs := h.slope hγ hz₁.le
  rw [div,lap,hp,mul_zero,sub_zero] at hs
  exact hs

end Latitude
end Vacuum.Exterior
