module

public import Vacuum.Analysis.Axis
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp

/-!
# An adapted metric for the forward angular flow

Shorten the rotational direction by a smooth rank-one correction to
the round metric. This controls the shear of the angular field even
when it is much larger than the desired exponential growth rate.
-/

@[expose] public section
noncomputable section
open InnerProductSpace Real

namespace Vacuum.Axial

/-- Squared norm, before the scalar conformal change. The inputs x,
D and E stand for height, rotational projection and round squared norm. -/
def compressed (L x D E : ℝ) := E - L * D^2 / (1 + L * radius x)

def scale (Λ z x : ℝ) := exp (-2*Λ * (x-z)^2)

def metric (L Λ z : ℝ) (y v : Space) :=
  scale Λ z (height y) * compressed L (height y) ⟪turn y,v⟫_ℝ (‖v‖^2)

variable {L Λ z x D E u : ℝ} {y v : Space}

theorem split (hL : 0 ≤ L) (hR : 0 ≤ radius x)
    (h : radius x * E = u^2 + D^2) :
    radius x * compressed L x D E = u^2 + D^2/(1 + L*radius x) := by
  have hT : 0 < 1 + L*radius x := by positivity
  rw [compressed, mul_sub, h]
  field_simp
  ring

theorem comparison (hL : 0 ≤ L) (hR : 0 ≤ radius x) (hr : radius x ≤ 1)
    (he : 0 ≤ E) (h : radius x * E = u^2 + D^2) :
    E/(1+L) ≤ compressed L x D E ∧ compressed L x D E ≤ E := by
  have hT : 0 < 1 + L*radius x := by positivity
  constructor
  · have h₀ : E / (1+L) ≤ E / (1+L*radius x) :=
      div_le_div_of_nonneg_left he hT (by nlinarith)
    apply h₀.trans
    rw [compressed, le_sub_iff_add_le, ← add_div, div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left (show D^2 ≤ radius x * E by nlinarith) hL]
  · exact sub_le_self _ (by positivity)

theorem scale_bounds (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1) (hx : |x| ≤ 1) :
    exp (-8*Λ) ≤ scale Λ z x ∧ scale Λ z x ≤ 1 := by
  have hh : (x-z)^2 ≤ 4 := by
    rw [abs_le] at hz hx
    nlinarith [hz.1,hz.2,hx.1,hx.2]
  exact ⟨exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hh hΛ]),
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))⟩

theorem equivalent (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1) (h : Tangent y v) :
    exp (-8*Λ)/(1+L) * ‖v‖^2 ≤ metric L Λ z y v ∧ metric L Λ z y v ≤ ‖v‖^2 := by
  have hr := h.range
  obtain ⟨a,b⟩ := comparison hL hr.2.1 hr.2.2 (sq_nonneg _) h.decompose
  obtain ⟨c,d⟩ := scale_bounds hΛ hz hr.1
  constructor
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul c a (by positivity) (exp_pos _).le
  · exact (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans
      (mul_le_of_le_one_left (sq_nonneg _) d)

/-- Half of the time derivative of the compressed metric. Here
X and Z are x' and D', and H is half of E'. -/
def change (L x D X Z H : ℝ) :=
  H - L*D*Z/(1+L*radius x) - L^2*D^2*x*X/(1+L*radius x)^2

def Jet.rate (J : Jet) (L x u D E : ℝ) :=
  change L x D (J.p * radius x)
    (-2*x*J.p*D + J.dh*u*radius x)
    (J.dp*u^2 - x*J.p*E + J.dh*u*D)

theorem diagonalization (J : Jet) (hL : 0 ≤ L) (hR : 0 ≤ radius x)
    (h : radius x * E = u^2 + D^2) :
    radius x * J.rate L x u D E =
      (radius x * J.dp - x*J.p) * u^2 +
      (-x*J.p/(1+L*radius x)) * (D^2/(1+L*radius x)) +
      radius x*J.dh*u*D/(1+L*radius x) := by
  have hT : 0 < 1+L*radius x := by positivity
  unfold Jet.rate change
  field_simp
  linear_combination -x*J.p*(1+L*radius x)^2 * h

variable {δ : ℝ}

theorem cross_term {T k : ℝ} (ht : 1 ≤ T) (hδ : 0 < δ)
    (hk : k^2 ≤ δ^2*T) :
    k*u*D/T ≤ δ * (u^2 + D^2/T) := by
  have hT : 0 < T := by linarith
  apply le_of_mul_le_mul_left _ hδ
  field_simp
  nlinarith [sq_nonneg (k*u - δ*D), mul_le_mul_of_nonneg_right hk (sq_nonneg u),
    mul_nonneg (sq_nonneg u) (mul_nonneg (sq_nonneg δ) hT.le), sq_nonneg (δ*D)]

def weightRate (Λ z x p : ℝ) := 2*Λ*(x-z)*p*radius x

/-- The assumptions on the two diagonal entries are independent of the
size of the azimuthal velocity. -/
structure Admissible (J : Jet) (δ L Λ z x : ℝ) : Prop where
  nonnegative : 0 ≤ weightRate Λ z x J.p
  meridian : radius x * J.dp - x * J.p ≤ δ + weightRate Λ z x J.p
  latitude : -x * J.p ≤ δ + weightRate Λ z x J.p
  twist : J.dh^2 ≤ δ^2 * L

theorem twist_bound {J : Jet}
    (hj : Admissible J δ L Λ z x) (hR : 0 ≤ radius x) :
    (radius x * J.dh)^2 ≤ δ^2 * (1 + L * radius x) := by
  have hr : radius x ≤ 1 := sub_le_self _ (sq_nonneg _)
  calc
    _ = radius x ^ 2 * J.dh ^ 2 := by rw [mul_pow]
    _ ≤ radius x * (δ^2 * L) :=
      mul_le_mul (by nlinarith) hj.twist (sq_nonneg _) hR
    _ ≤ _ := by nlinarith [sq_nonneg δ]

/-- Half the derivative of the weighted metric is at most twice
δ times the metric. The pole case is computed separately. -/
theorem rate_bound {J : Jet} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hj : Admissible J δ L Λ z x) (hr : 0 ≤ radius x)
    (he : 0 ≤ E) (h : radius x * E = u^2 + D^2) :
    J.rate L x u D E - weightRate Λ z x J.p * compressed L x D E ≤
      2 * δ * compressed L x D E := by
  rcases hr.eq_or_lt with h0|hR
  · rw [← h0,zero_mul] at h
    have hu : u = 0 := by nlinarith [sq_nonneg D]
    have hd : D = 0 := by nlinarith [sq_nonneg u]
    have hg := hj.latitude
    simp [weightRate,← h0] at hg
    simp [Jet.rate,change,compressed,weightRate,← h0,hu,hd]
    nlinarith [mul_le_mul_of_nonneg_right hg he]
  have hT : 1 ≤ 1 + L*radius x := le_add_of_nonneg_right (by positivity)
  have h1 : -x*J.p/(1+L*radius x) ≤ δ + weightRate Λ z x J.p := by
    rw [div_le_iff₀ (by linarith)]
    exact hj.latitude.trans (le_mul_of_one_le_right (add_nonneg hδ.le hj.nonnegative) hT)
  apply le_of_mul_le_mul_left _ hR
  rw [mul_sub,diagonalization J hL hR.le h,
    mul_left_comm (radius x) (weightRate ..),mul_left_comm (radius x) (2*δ),
    split hL hR.le h]
  have hu := mul_le_mul_of_nonneg_right hj.meridian (sq_nonneg u)
  have hd := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D^2/(1+L*radius x) by positivity)
  have hs := cross_term (u := u) (D := D) hT hδ (twist_bound hj hR.le)
  simp only [div_eq_mul_inv] at hd hs ⊢
  linarith only [hu,hd,hs]

end Vacuum.Axial
