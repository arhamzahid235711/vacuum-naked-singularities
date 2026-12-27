module

public import Vacuum.Global.Lorentz
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Continuous null initial data at an exit

At a point of an ambient chart, a future timelike velocity is a sum of
four independent null vectors. Extend the vectors by a quadratic correction
along the local time orientation. This construction needs only continuity
of the metric and the time orientation. The operator norm controls the
coordinate acceleration on a common smaller closed ball.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric Set
namespace Vacuum.Global

/-- Metric, time orientation and Christoffel symbol in a coordinate chart.
Their values off the chart range are immaterial. -/
structure CoordinateData where
  g : R4 → Bilinear4
  T : R4 → R4
  Γ : R4 → Symbol4

namespace CoordinateData
variable (D : CoordinateData)

/-- The pointwise regularity needed by the exit argument. -/
structure RegularAt (p : R4) : Prop where
  metric : ContinuousAt D.g p
  time : ContinuousAt D.T p
  symbol : ContinuousAt D.Γ p
  signature : Lorentzian (D.g p)
  orient : D.g p (D.T p) (D.T p) < 0

def timelike (p v : R4) := FutureTimelike (D.g p) (D.T p) v

def null (p v : R4) := FutureNull (D.g p) (D.T p) v

def discr (w p : R4) :=
  D.g p (D.T p) w ^ 2 - D.g p (D.T p) (D.T p) * D.g p w w

def correction (w p : R4) :=
  (-(D.g p (D.T p) w) - √(D.discr w p)) / D.g p (D.T p) (D.T p)

def launch (w p : R4) := w + D.correction w p • D.T p

def acceleration (p v : R4) := -(D.Γ p v v)

variable {D} {p w : R4}

theorem discr_pos (h : D.null p w) : 0 < D.discr w p := by
  unfold discr
  rw [h.1, mul_zero, sub_zero]
  exact sq_pos_of_ne_zero h.2.ne

theorem launch_at_null (h : D.null p w) : D.launch w p = w := by
  simp only [launch, correction, discr, h.1, mul_zero, sub_zero,
    Real.sqrt_sq_eq_abs, abs_of_neg h.2, sub_self, zero_div, zero_smul, add_zero]

theorem RegularAt.discr_continuous (h : D.RegularAt p) (w : R4) :
    ContinuousAt (D.discr w) p := by
  have hT := h.metric.clm_apply h.time
  have hw := h.metric.clm_apply (continuousAt_const (y := w))
  exact ((hT.clm_apply (continuousAt_const (y := w))).pow 2).sub
    ((hT.clm_apply h.time).mul (hw.clm_apply (continuousAt_const (y := w))))

theorem RegularAt.launch_continuous (h : D.RegularAt p) (w : R4) :
    ContinuousAt (D.launch w) p := by
  have hT := h.metric.clm_apply h.time
  have hac := hT.clm_apply h.time
  have hbc := hT.clm_apply (continuousAt_const (y := w))
  have hl : ContinuousAt (D.correction w) p :=
    (hbc.neg.sub (h.discr_continuous w).sqrt).div hac h.orient.ne
  exact (continuousAt_const (y := w)).add (hl.smul h.time)

theorem RegularAt.launch_null (h : D.RegularAt p) (hd : 0 < D.discr w p) :
    D.null p (D.launch w p) := by
  let a := D.g p (D.T p) (D.T p)
  let b := D.g p (D.T p) w
  let c := D.g p w w
  let l := D.correction w p
  have ha : a ≠ 0 := h.orient.ne
  have hla : l * a = -b - √(D.discr w p) := div_mul_cancel₀ _ ha
  have hlin : b + l * a = -√(D.discr w p) := by rw [hla]; ring
  have hsq : (b + l*a)^2 = b^2 - a*c := by
    rw [hlin, neg_sq, Real.sq_sqrt hd.le]
    rfl
  constructor
  · unfold launch
    simp only [map_add, map_smul, smul_eq_mul]
    change c + l*b + l*(D.g p w (D.T p) + l*a) = 0
    rw [h.signature.symm w (D.T p)]
    change c + l*b + l*(b + l*a) = 0
    apply (mul_eq_zero.mp (show (c + l*b + l*(b + l*a)) * a = 0 by
      linear_combination hsq)).resolve_right ha
  · unfold launch
    rw [map_add, map_smul, smul_eq_mul]
    change b + l*a < 0
    rw [hlin]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr hd)

/-- A uniform operator bound on the connection controls the acceleration
for every velocity, including arbitrary angular components. -/
theorem acceleration_bound {C : ℝ} (h : ‖D.Γ p‖ ≤ C) (v : R4) :
    ‖D.acceleration p v‖ ≤ C * ‖v‖ ^ 2 := by
  rw [acceleration, norm_neg, sq, ← mul_assoc]
  apply ((D.Γ p v).le_opNorm v).trans
  exact mul_le_mul_of_nonneg_right (((D.Γ p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg v))) (norm_nonneg v)


/-- One radius and one acceleration constant work for all four null
fields. Even away from the centre the launch vectors are exactly null in
the metric at their starting point. -/
theorem launch_data {U : Set R4} (ho : IsOpen U) (hp : p ∈ U)
    (hr : ∀ y ∈ U, D.RegularAt y) {u : R4} (hu : D.timelike p u) :
    ∃ (B : R4 ≃L[ℝ] R4) (Z : Fin 4 → R4 → R4) (R C : ℝ),
      B 1 = u ∧ 0 < R ∧ 0 ≤ C ∧ closedBall p R ⊆ U ∧
      (∀ i, Z i p = B (Pi.single i 1)) ∧
      (∀ y ∈ closedBall p R, ‖D.Γ y‖ ≤ C ∧ ∀ i, ContinuousAt (Z i) y ∧ D.null y (Z i y)) := by
  have h := hr p hp
  obtain ⟨B, hsum, hcols⟩ := h.signature.null_basis h.orient hu
  let w (i : Fin 4) := B (Pi.single i 1)
  let C := ‖D.Γ p‖ + 1
  have hC : ‖D.Γ p‖ < C := lt_add_one _
  have he : ∀ᶠ y in 𝓝 p, y ∈ U ∧ ‖D.Γ y‖ ≤ C ∧ ∀ i, 0 < D.discr (w i) y := by
    have hnt : ContinuousAt (fun y => ‖D.Γ y‖) p := ContinuousAt.norm (f := D.Γ) h.symbol
    have hnb : ∀ᶠ y in 𝓝 p, ‖D.Γ y‖ < C := hnt.tendsto.eventually (eventually_lt_nhds hC)
    refine Filter.Eventually.and (ho.mem_nhds hp)
      ((hnb.mono fun _ hy => hy.le).and (eventually_all.mpr ?_))
    intro i
    exact (h.discr_continuous (w i)).tendsto.eventually
      (eventually_gt_nhds (discr_pos (hcols i)))
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨B, fun i => D.launch (w i), R, C, hsum, hR, (norm_nonneg (D.Γ p)).trans hC.le,
    fun _ hy => (hb hy).1, fun i => launch_at_null (hcols i), ?_⟩
  intro y hy
  obtain ⟨hU,hΓ,hd⟩ := hb hy
  exact ⟨hΓ, fun i => ⟨(hr y hU).launch_continuous _, (hr y hU).launch_null (hd i)⟩⟩

end CoordinateData
end Vacuum.Global
