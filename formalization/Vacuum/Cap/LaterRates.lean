module

public import Vacuum.Cap.OutgoingRates

/-! Single-ray suprema for the remaining shapes and the spatial
components of the screen. Their common right hand side is the
activated integral from the first angular estimate. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face.Along

open Geometry Spin Shell Complex Spherical Calc Round Set

variable {P : Face} {n : ℕ} {ε t : ℝ} {L : Line}
variable (h : P.Along n ε L)
include h

theorem outgoing_regular : L.regular P.outgoing :=
  fun s hs => (h.samples s hs).entry_reg .Cbar

theorem angle_regular (i : Slot) : L.regular (D (axis i) P.outgoing) :=
  fun s hs => D_regular _ (show ContDiffAt ℝ 2 P.outgoing (L.point s) from
    (h.samples s hs).entry_two .Cbar) (by norm_num)

theorem scalar_regular : L.regular P.traceL := fun s hs => (h.samples s hs).traceL_reg

theorem outgoing (ht : t ∈ L.ray) :
    normSq (P.outgoing (L.point t)) ≤ 16384*48 * L.integrate (P.activated ε) :=
  h.activated_cost.solve_plain first_factor h.outgoing_regular h.seam.outgoing
    (by norm_num) (fun _ hs => (h.samples _ hs).shape_rate) ht

theorem angle (ht : t ∈ L.ray) :
    angular P.outgoing (L.point t) ≤ 16384*672 * L.integrate (P.activated ε) := by
  have hh (i : Slot) (hi : Horizontal i) :
      normSq (D (axis i) P.outgoing (L.point t)) ≤ 16384*336 * L.integrate (P.activated ε) :=
    h.activated_cost.solve first_factor (h.angle_regular i) (h.seam.outgoing_gradient i hi)
      (by norm_num) (fun _ hs => (h.samples _ hs).shape_angle hi) ht
  unfold angular
  linarith only [hh 2 (.inl rfl),hh 3 (.inr rfl)]

theorem outgoing_full (ht : t ∈ L.ray) :
    full P.outgoing (L.point t) ≤ 16384*720 * L.integrate (P.activated ε) := by
  unfold full square
  linarith only [h.outgoing ht,h.angle ht]

theorem scalar (ht : t ∈ L.ray) :
    normSq (P.traceL (L.point t)) ≤ 10^12 * L.integrate (P.activated ε) := by
  let a := 16384*16 * L.integrate (P.exposure ε)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) h.exposure_cost.total
  have hh := h.exposure_cost.plus_constant ha
  have he (s : ℝ) (hs : s ∈ L.ray) :
      normSq (rate 1 P.traceL (L.point s)) ≤ 64*(P.exposure ε (L.point s) + a) :=
    (h.samples s hs).scalar_rate.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (h.trace hs) _) (by norm_num))
  have hu := hh.solve_plain first_factor h.scalar_regular h.seam.traceL (by norm_num) he ht
  have hd := h.exposure_cost.add_constant ha
  unfold a at hu hd
  linarith only [hu,hd,h.cost_order,h.activated_cost.total]

theorem screen_spatial (ht : t ∈ L.ray) {j : Slot} (hj : j ≠ 0) :
    normSq (P.coordinate j (L.point t)) ≤ 10^13 * L.integrate (P.activated ε) := by
  let a := 16384*16 * L.integrate (P.exposure ε)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) h.exposure_cost.total
  have hh := h.activated_cost.plus_constant ha
  have hz (s : ℝ) : angles (L.point s) ∈ disk := by
    rw [Line.point,angle_place]
    exact L.disk
  have he (s : ℝ) (hs : s ∈ L.ray) :
      normSq (rate 1 (P.coordinate j) (L.point s)) ≤ 256*(P.activated ε (L.point s) + a) :=
    ((h.samples s hs).angular_rate (hz s) hj).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (h.trace hs) _) (by norm_num))
  have hu := hh.solve_plain first_factor (h.coord_regular j) (h.seam.coord j) (by norm_num) he ht
  have hd := h.activated_cost.add_constant ha
  unfold a at hu hd
  linarith only [hu,hd,h.cost_order,h.activated_cost.total]

theorem screen_velocity (ht : t ∈ L.ray) (j : Slot) :
    P.drift 2 j (L.point t)^2 + P.drift 3 j (L.point t)^2 ≤
      10^13 * L.integrate (P.activated ε) := by
  by_cases hj : j = 0
  · subst j
    linarith only [h.screen_divided ht,h.cost_order,h.activated_cost.total]
  · have hh := h.screen_spatial ht hj
    rwa [P.coordinate_identity (L.annular ht),componentWeight,ite_eq_right hj,one_mul] at hh

end Vacuum.Cap.Comparison.Face.Along
