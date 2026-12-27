module

public import Vacuum.Global.NullPropagation

/-!
# A one-sided estimate for the conformal factor

At an authentic point of the reduced cylinder the conformal fields
satisfy g(∇Θ,∇Θ)=2 Θ s. When the time component has the correct sign
we can estimate dΘ in **every** normalized causal direction, including
at a degenerate future tip. No smoothness of a global null boundary
is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

private theorem sum_apply (a b : R4 →L[ℝ] ℝ) (u : R4) :
    (a+b) u = a u + b u := rfl

private theorem diff_apply (a b : R4 →L[ℝ] ℝ) (u : R4) :
    (a-b) u = a u - b u := rfl

private theorem scale_apply (a : ℝ) (b : R4 →L[ℝ] ℝ) (u : R4) :
    (a • b) u = a * b u := rfl

variable {g : Bilinear4} {U v Y : R4}

/-- A timelike vector has nonzero pairing with another timelike vector.
No orientation hypothesis is necessary. -/
theorem Lorentzian.time_pair_ne (h : Lorentzian g) (hU : g U U < 0)
    (hY : g Y Y < 0) : g U Y ≠ 0 := by
  obtain ⟨A,k,hk,ht,hA⟩ := h.adapt hU
  obtain ⟨y,rfl⟩ := A.surjective Y
  intro he
  rw [← ht,hA,mink_time_left] at he
  have hy : y 0 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk.ne')
  rw [hA] at hY
  have hneg := neg_of_mul_neg_right hY hk.le
  unfold mink at hneg
  rw [hy] at hneg
  nlinarith only [hneg,sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (y 3)]

theorem Lorentzian.orthogonal_nonneg (h : Lorentzian g) (hU : g U U < 0) (he : g U Y = 0) :
    0 ≤ g Y Y := le_of_not_gt fun hneg => h.time_pair_ne hU hneg he

theorem Lorentzian.causal_pair (h : Lorentzian g) (hU : g U U < 0)
    (hY : g Y Y ≤ 0) (hy : g U Y ≤ 0) (hv : g v v ≤ 0) (ht : g U v < 0) :
    g Y v ≤ 0 := by
  rcases hy.eq_or_lt with he|hp
  · have hzero : g Y Y = 0 := le_antisymm hY (h.orthogonal_nonneg hU he)
    by_cases h0 : Y = 0
    · simp [h0]
    exact (h.null_pair_ne hU hzero h0 he).elim
  have hz := h.orthogonal_nonneg hU (Y := g U v • Y - g U Y • v) (by
    simp [map_smul,mul_comm])
  simp only [map_sub, map_smul, diff_apply, scale_apply,
    smul_eq_mul, h.symm v Y] at hz
  have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g U v)) hY
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g U Y)) hv
  by_contra! he
  linarith only [hz,h1,h2,mul_pos (mul_pos_of_neg_of_neg ht hp) he]

/-- At an authentic point, the pair of conformal fields needed for
the one-sided barrier. U is the vertical future time field. -/
structure FactorPair (g : Bilinear4) (U Y : R4) (Θ s : ℝ) : Prop where
  signature : Lorentzian g
  timelike : g U U < 0
  identity : g Y Y = 2 * Θ * s

namespace FactorPair
variable {Θ s d S B : ℝ} (h : FactorPair g U Y Θ s)
include h

theorem noncritical (hp : 0 < Θ) (hs : s < 0) : g U Y ≠ 0 :=
  h.signature.time_pair_ne h.timelike (by
    rw [h.identity]
    exact mul_neg_of_pos_of_neg (by positivity) hs)

/-- Normalize the tested causal velocity by dτ(v)=1. A uniform upper
bound on −g(U,v) is all that is needed here. -/
theorem estimate (hΘ : 0 ≤ Θ) (hd : 0 < d) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hs : s ≤ S) (hneg : g U Y ≤ 0) (hgap : s ≤ 0 ∨ g U Y ≤ -d)
    (hv : g v v ≤ 0) (ht : g U v < 0) (hb : -g U v ≤ B) :
    g Y v ≤ (S/d * B) * Θ := by
  rcases hgap with hn|hg
  · have hY : g Y Y ≤ 0 := by
      rw [h.identity]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    exact (h.signature.causal_pair h.timelike hY hneg hv ht).trans (by positivity)
  let a := S/d * Θ
  have ha : 0 ≤ a := by unfold a; positivity
  have he : a*d = S*Θ := by unfold a; field_simp
  have htime : g U (Y + a • U) ≤ 0 := by
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_nonpos hneg (mul_nonpos_of_nonneg_of_nonpos ha h.timelike.le)
  have hquad : g (Y + a • U) (Y + a • U) ≤ 0 := by
    simp only [map_add,map_smul,sum_apply,scale_apply,
      smul_eq_mul,h.signature.symm Y U,h.identity]
    linarith only [he,mul_le_mul_of_nonneg_left hs hΘ,mul_le_mul_of_nonneg_left hg ha,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) h.timelike.le]
  have hle := h.signature.causal_pair h.timelike hquad htime hv ht
  simp only [map_add,map_smul,sum_apply,scale_apply] at hle
  rw [show S/d * B * Θ = a * B by unfold a; ring]
  linarith only [hle,mul_le_mul_of_nonneg_left hb ha]

end FactorPair
end Vacuum.Global
