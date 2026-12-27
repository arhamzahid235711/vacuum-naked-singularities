module

public import Vacuum.Cap.InitialTrace

/-! The true trace gradient and the time component of the moving
screen are controlled before applying the incoming Hodge estimate.
The bounds are pointwise on the ray after integrating its cost. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face.Along

open Geometry Spin Shell Complex Spherical Calc Round Set

variable {P : Face} {n : ℕ} {ε : ℝ} {L : Line} {t : ℝ}
variable (h : P.Along n ε L)
include h

theorem trace (ht : t ∈ L.ray) :
    normSq (P.traceN (L.point t)) ≤ 16384*16 * L.integrate (P.exposure ε) :=
  h.exposure_cost.solve_plain second_factor h.trace_regular h.seam.trace (by norm_num)
    (fun s hs => (h.samples s hs).trace_rate) ht

theorem trace_angle (ht : t ∈ L.ray) :
    angular P.traceN (L.point t) ≤ 16384*320 * L.integrate (P.exposure ε) := by
  have hh (i : Slot) (hi : Horizontal i) :
      normSq (D (axis i) P.traceN (L.point t)) ≤ 16384*160 * L.integrate (P.exposure ε) :=
    h.exposure_cost.solve second_factor (h.trace_angle_regular i) (h.seam.gradient i hi)
      (by norm_num) (fun s hs => (h.samples s hs).trace_angle hi) ht
  unfold angular
  linarith only [hh 2 (.inl rfl),hh 3 (.inr rfl)]

theorem boost (ht : t ∈ L.ray) :
    normSq (P.boost (L.point t)) ≤ 16384*36 * L.integrate (P.exposure ε) :=
  h.exposure_cost.solve_plain first_factor h.boost_regular h.seam.boost (by norm_num)
    (fun s hs => (h.samples s hs).boost_rate) ht

theorem screen_divided (ht : t ∈ L.ray) :
    P.drift 2 0 (L.point t) ^ 2 + P.drift 3 0 (L.point t) ^ 2 ≤
      4096*64*(16384*36+1) * L.integrate (P.exposure ε) := by
  have hg (s : ℝ) (hs : s ∈ L.ray) :
      normSq (rate 1 (P.coordinate 0) (L.point s)) ≤
        64*(16384*36*L.integrate (P.exposure ε) + s^2 * P.exposure ε (L.point s)) :=
    (h.samples s hs).divided_rate.trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (h.boost hs) _) (by norm_num))
  have hd := h.exposure_cost.divided_rate first_factor (h.coord_regular 0)
    (h.seam.coord 0) (by norm_num) hg ht
  rw [P.coordinate_identity (L.annular ht),componentWeight,ite_eq_left rfl,
    show L.point t 0 = t from rfl] at hd
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht.1)
  linarith only [hd]

theorem first (ht : t ∈ L.ray) :
    P.first (L.point t) ≤ 10^12 * L.integrate (P.exposure ε) := by
  unfold Face.first square
  linarith only [h.boost ht,h.screen_divided ht,h.exposure_cost.total]

end Vacuum.Cap.Comparison.Face.Along
