module

public import Vacuum.Analysis.AxialDerivative
public import Vacuum.Analysis.Angular

/-!
# Differential growth on the product of the line and the sphere

Fix the axial velocity before choosing the perturbation tolerance.
The angular path and the variation can vary with the repair scale.
The estimate requires the velocity and its first derivative only
along the actual path and holds for every segment length.
-/

@[expose] public section
noncomputable section
open Real Set

namespace Vacuum.Axial

def length (r : ℝ) (v : Space) := √(r^2 + ‖v‖^2)
def energy (L Λ z r : ℝ) (y v : Space) := r^2 + metric L Λ z y v
def lower (L Λ : ℝ) := exp (-8*Λ)/(1+L)
def coefficient (L Λ : ℝ) := 2 + 2*L + L^2 + 4*Λ
def tolerance (L Λ δ : ℝ) := 2*δ * lower L Λ / coefficient L Λ

variable {L Λ z r δ η : ℝ} {y v : Space}

theorem length_sq (r : ℝ) (v : Space) : length r v ^ 2 = r^2 + ‖v‖^2 :=
  sq_sqrt (by positivity)

theorem length_bounds (r : ℝ) (v : Space) : |r| ≤ length r v ∧ ‖v‖ ≤ length r v := by
  have hn : 0 ≤ length r v := sqrt_nonneg _
  constructor <;> nlinarith [length_sq r v,sq_abs r,norm_nonneg v]

theorem lower_bounds (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    0 < lower L Λ ∧ lower L Λ ≤ 1 :=
  ⟨div_pos (exp_pos _) (by positivity), (div_le_self (exp_pos _).le
    (le_add_of_nonneg_right hL)).trans (exp_le_one_iff.mpr (by linarith))⟩

theorem energy_bounds (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1)
    (h : Tangent y v) (r : ℝ) :
    lower L Λ * length r v ^ 2 ≤ energy L Λ z r y v ∧
    energy L Λ z r y v ≤ length r v ^ 2 := by
  obtain ⟨h₁,h₂⟩ := equivalent hL hΛ hz h
  rw [length_sq,energy,mul_add]
  exact ⟨add_le_add (mul_le_of_le_one_left (sq_nonneg _) (lower_bounds hL hΛ).2) h₁,
    add_le_add le_rfl h₂⟩

theorem tolerance_pos (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    0 < tolerance L Λ δ := by
  have h := (lower_bounds hL hΛ).1
  unfold tolerance coefficient
  positivity

theorem energy_rate {J : Jet} {u w : Space} {s : ℝ}
    (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1) (hδ : 0 < δ)
    (hj : Admissible J δ L Λ z (height y)) (h : Tangent y v)
    (hu : ‖u‖ ≤ η) (hw : ‖w‖ ≤ η * length r v) (hs : |s| ≤ η * length r v)
    (small : η ≤ tolerance L Λ δ) :
    r*s + rate L Λ z y v (J.velocity y + u) (J.variation y v + w) ≤
      4 * δ * energy L Λ z r y v := by
  have he := model_bound hL hδ hj h
  have hb := energy_bounds hL hΛ hz h r
  have hr := length_bounds r v
  have hc : 0 < coefficient L Λ := by unfold coefficient; positivity
  have h1 : r*s ≤ η * length r v ^ 2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul hr.1 hs (abs_nonneg _) (sqrt_nonneg _)).trans_eq (by ring)
  have h2 := (le_abs_self _).trans (rate_error hL hΛ hz h hr.2 hu hw)
  have h3 : coefficient L Λ * η * length r v ^ 2 ≤ 2*δ * energy L Λ z r y v := by
    rw [tolerance, le_div_iff₀ hc, mul_comm η] at small
    exact (mul_le_mul_of_nonneg_right small (sq_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb.1 (by positivity))
  rw [rate_add]
  unfold coefficient at h3
  unfold energy at h3 ⊢
  linarith only [h1,h2,h3,he,mul_nonneg hδ.le (sq_nonneg r)]

/-- The radial variation r and the projected variation V follow the
linearized equation up to the displayed ambient errors. There is no
axial hypothesis on the errors. -/
structure Segment (Y V : ℝ → Space) (r : ℝ → ℝ) (P : ℝ → Jet)
    (a b η : ℝ) : Prop where
  tangent : ∀ t ∈ Icc a b, Tangent (Y t) (V t)
  ode : ∀ t ∈ Icc a b, ∃ (u w : Space) (s : ℝ),
    HasDerivAt Y ((P t).velocity (Y t) + u) t ∧
    HasDerivAt V ((P t).variation (Y t) (V t) + w) t ∧
    HasDerivAt r s t ∧ ‖u‖ ≤ η ∧
    ‖w‖ ≤ η * length (r t) (V t) ∧ |s| ≤ η * length (r t) (V t)

variable {Y V : ℝ → Space} {R : ℝ → ℝ} {P : ℝ → Jet} {a b : ℝ}

theorem Segment.control (h : Segment Y V R P a b η)
    (hab : a ≤ b) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1) (hδ : 0 < δ)
    (hj : ∀ t ∈ Icc a b, Admissible (P t) δ L Λ z (height (Y t)))
    (small : η ≤ tolerance L Λ δ) :
    lower L Λ * length (R b) (V b) ^ 2 ≤
      length (R a) (V a) ^ 2 * exp (8*δ * (b-a)) := by
  let F := fun t => energy L Λ z (R t) (Y t) (V t)
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ f : ℝ, HasDerivAt F f t ∧ f ≤ 8*δ * F t := by
    obtain ⟨u,w,s,hy,hv,hr,hu,hw,hs⟩ := h.ode t ht
    refine ⟨_,(hr.fun_pow 2).fun_add (metric_deriv (Λ := Λ) (z := z) hL
      (h.tangent t ht) hy hv),?_⟩
    have hh := energy_rate hL hΛ hz hδ (hj t ht) (h.tangent t ht) hu hw hs small
    norm_num
    unfold F
    linarith only [hh]
  have hc : ContinuousOn F (Icc a b) := by
    intro t ht
    obtain ⟨_,h',_⟩ := hd t ht
    exact h'.continuousAt.continuousWithinAt
  have hi := (energy_bounds hL hΛ hz (h.tangent a (left_mem_Icc.mpr hab)) (R a)).2
  apply (energy_bounds hL hΛ hz (h.tangent b (right_mem_Icc.mpr hab)) (R b)).1.trans
  rw [← gronwallBound_ε0]
  refine le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun t => 8*δ * F t) hc ?_ hi (by simp) b (right_mem_Icc.mpr hab)
  intro t ht r hr
  obtain ⟨_,h',hb⟩ := hd t (Ico_subset_Icc_self ht)
  exact h'.hasDerivWithinAt.liminf_right_slope_le (hb.trans_lt hr)

def prefactor (L Λ : ℝ) := √((lower L Λ)⁻¹)

theorem prefactor_ge (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) : 1 ≤ prefactor L Λ := by
  obtain ⟨hp,hb⟩ := lower_bounds hL hΛ
  exact one_le_sqrt.mpr ((one_le_inv₀ hp).mpr hb)

/-- The desired exponent is 4δ. The prefactor and the perturbation
tolerance are both independent of the elapsed time b-a. -/
theorem Segment.distortion (h : Segment Y V R P a b η)
    (hab : a ≤ b) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hz : |z| ≤ 1) (hδ : 0 < δ)
    (hj : ∀ t ∈ Icc a b, Admissible (P t) δ L Λ z (height (Y t)))
    (small : η ≤ tolerance L Λ δ) :
    length (R b) (V b) ≤ prefactor L Λ * exp (4*δ*(b-a)) * length (R a) (V a) := by
  have hl := (lower_bounds hL hΛ).1
  have hC : 0 ≤ prefactor L Λ := sqrt_nonneg _
  have h₁ : 0 ≤ length (R a) (V a) := sqrt_nonneg _
  apply (pow_le_pow_iff_left₀ (sqrt_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,mul_pow,prefactor,sq_sqrt (inv_nonneg.mpr hl.le),← Real.exp_natCast_mul]
  norm_num
  rw [show 2 * (4*δ*(b-a)) = 8*δ*(b-a) by ring, mul_assoc,
    le_inv_mul_iff₀ hl, mul_comm (exp _)]
  exact h.control hab hL hΛ hz hδ hj small

/-- A single pair (C,η) for every perturbed trajectory in the band.
The middle latitude is fixed by the profile before choosing C and η. -/
theorem uniform_distortion {J : ℝ → Jet} (hz : |z| < 1) (hδ : 0 < δ)
    (hp : ContinuousOn (fun x => (J x).p) (Icc (-1) 1))
    (hp' : ContinuousOn (fun x => (J x).dp) (Icc (-1) 1))
    (hh' : ContinuousOn (fun x => (J x).dh) (Icc (-1) 1))
    (hs : ∀ x ∈ Icc (-1:ℝ) 1, Shape (J x) δ z x) :
    ∃ C η : ℝ, 1 ≤ C ∧ 0 < η ∧
      ∀ (Y V : ℝ → Space) (R : ℝ → ℝ) (a b : ℝ), a ≤ b →
        Segment Y V R (fun t => J (height (Y t))) a b η →
        length (R b) (V b) ≤ C * exp (4*δ*(b-a)) * length (R a) (V a) := by
  obtain ⟨L,Λ,hL,hΛ,hJ⟩ := choose_metric (P := J) isCompact_Icc hδ
    continuousOn_id continuousOn_const hp hp' hh' hs
  refine ⟨prefactor L Λ,tolerance L Λ δ,prefactor_ge hL hΛ,
    tolerance_pos hL hΛ hδ,fun Y V R a b hab h => ?_⟩
  exact h.distortion hab hL hΛ hz.le hδ
    (fun t ht => hJ (height (Y t)) (abs_le.mp (h.tangent t ht).range.1)) le_rfl

end Vacuum.Axial
