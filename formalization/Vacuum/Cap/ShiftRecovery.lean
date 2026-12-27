module

public import Vacuum.Cap.LongitudinalGap

/-! True longitudinal and shift recovery, including division of the
time component by u after integration. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Set

namespace Line

theorem at_angle (L : Line) (t : ℝ) : angles (L.point t) ∈ Round.disk := by
  rw [point,angle_place]
  exact L.disk

theorem Cost.plain {L : Line} {U : Vec → ℝ} {c t : ℝ} {f : Scalar}
    (h : L.Cost U) (hf : L.regular f) (hz : L.zeroTrace f)
    (hc : 0 ≤ c) (he : ∀ s ∈ L.ray,
      normSq (normal f (L.point s)) ≤ c * U (L.point s)) (ht : t ∈ L.ray) :
    normSq (f (L.point t)) ≤ 4*c * L.integrate U :=
  h.primitive hf hz hc (fun s hs => (he s hs).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (h.nonneg _ hs) (loss_large (L.annular hs))) hc)) ht

end Line

namespace Face.Along

variable {L : Line} {P : Face} {n : ℕ} {ε t : ℝ}
variable (h : P.Along n ε L)
include h

theorem longitudinal (ht : t ∈ L.ray) :
    normSq (P.long (L.point t)) ≤ 10^10 * L.integrate (P.exposure ε) := by
  let a := 16384*36 * L.integrate (P.exposure ε)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) h.exposure_cost.total
  have hh := h.exposure_cost.plus_constant ha
  have he (s : ℝ) (hs : s ∈ L.ray) :
      normSq (normal P.long (L.point s)) ≤ 1024*(P.exposure ε (L.point s) + a) :=
    ((h.samples s hs).long_rate (L.at_angle s)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (h.boost hs) _) (by norm_num))
  have hu := hh.plain (f:=P.long) (fun s hs => (h.samples s hs).long_regular) h.seam.long
    (by norm_num) he ht
  have hd := h.exposure_cost.add_constant ha
  unfold a at hu hd
  linarith only [hu,hd,h.exposure_cost.total]

theorem shift_divided (ht : t ∈ L.ray) :
    P.drift 1 0 (L.point t)^2 ≤ 10^12 * L.integrate (P.exposure ε) := by
  have hh (s : ℝ) (hs : s ∈ L.ray) :
      normSq (normal (P.shift 0) (L.point s)) ≤
        64*(10^10*L.integrate (P.exposure ε)+ s^2*P.exposure ε (L.point s)) :=
    (h.samples s hs).shift_zero_rate.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (h.longitudinal hs) _) (by norm_num))
  have hd := h.exposure_cost.divided (f:=P.shift 0)
    (fun s hs => (h.samples s hs).shift_regular _) (h.seam.shift _) (by norm_num) hh ht
  rw [P.shift_identity (L.annular ht),componentWeight,ite_eq_left rfl,
    show L.point t 0 = t from rfl] at hd
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht.1)
  linarith only [hd,mul_nonneg (sq_nonneg t) h.exposure_cost.total]

theorem shift_velocity (ht : t ∈ L.ray) (j : Slot) :
    P.drift 1 j (L.point t)^2 ≤ 10^12 * L.integrate (P.exposure ε) := by
  by_cases hj : j=0
  · subst j
    exact h.shift_divided ht
  let a := 16384*36 * L.integrate (P.exposure ε)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) h.exposure_cost.total
  have hh := h.exposure_cost.plus_constant ha
  have he (s : ℝ) (hs : s ∈ L.ray) :
      normSq (normal (P.shift j) (L.point s)) ≤ 128*(P.exposure ε (L.point s) + a) :=
    ((h.samples s hs).shift_spatial_rate (L.at_angle s) hj).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (h.boost hs) _) (by norm_num))
  have hu := hh.plain (f:=P.shift j) (fun s hs => (h.samples s hs).shift_regular j)
    (h.seam.shift _) (by norm_num) he ht
  rw [P.shift_identity (L.annular ht),componentWeight,ite_eq_right hj,one_mul] at hu
  have hd := h.exposure_cost.add_constant ha
  unfold a at hu hd
  linarith only [hu,hd,h.exposure_cost.total]

theorem all_velocity (ht : t ∈ L.ray) (i j : Slot) :
    P.drift i j (L.point t)^2 ≤ 10^13 * L.integrate (P.activated ε) := by
  have hy := h.screen_velocity ht j
  fin_cases i
  · have hs := h.samples t ht
    have he : P.drift 0 j (L.point t) = 0 := by
      simp [drift,velocity,hs.here.N_left,hs.here.N_right]
    change P.drift 0 j (L.point t)^2 ≤ _
    rw [he]
    linarith only [h.activated_cost.total]
  · change P.drift 1 j (L.point t)^2 ≤ _
    linarith only [h.shift_velocity ht j,h.cost_order,h.activated_cost.total]
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hy
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hy

end Face.Along
end Vacuum.Cap.Comparison
