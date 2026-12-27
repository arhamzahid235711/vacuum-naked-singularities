module

public import Vacuum.Global.NullPropagation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Physical-affine estimates for finite exits (MS-5f and MS-5g)

All derivatives below use the physical affine parameter. T is a bounded
temporal function, w its derivative, Ω the compactifying factor and m a
positive function separating the past boundary. The logarithmic speed
estimate bounds w/Ω². The derivative of 1/Ω then stays bounded. This
argument uses no choice of order of vanishing for Ω at infinity.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem antitone_of_slope {S : Set ℝ} (hs : Convex ℝ S) {f : ℝ → ℝ}
    (h : ∀ t ∈ S, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ 0) : AntitoneOn f S := by
  apply antitoneOn_of_deriv_nonpos hs
  · intro t ht
    obtain ⟨d,hd,_⟩ := h t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d,hd,_⟩ := h t (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨d,hd,hn⟩ := h t (interior_subset ht)
  rwa [hd.deriv]

/-- Pointwise inequalities induced by regular compactified coordinates.
The upper acceleration comparison is enough. The lower bound on the
defining function is needed only on the physical side. -/
structure ExitScalarAt (T w Ω m : ℝ → ℝ) (K M t : ℝ) : Prop where
  top : T t ≤ M
  forward : 0 < w t
  conformal : 0 < Ω t
  inside : 0 < m t
  time : HasDerivAt T (w t) t
  slopes : ∃ r v d : ℝ, HasDerivAt w r t ∧ HasDerivAt Ω v t ∧ HasDerivAt m d t ∧
    r - 2 * v * w t / Ω t ≤ K * w t ^ 2 ∧ |v| ≤ K * w t ∧ -K * m t * w t ≤ d

namespace ExitScalarAt
variable {T w Ω m : ℝ → ℝ} {K M a b t : ℝ}

theorem log_speed (h : ExitScalarAt T w Ω m K M t) :
    ∃ d : ℝ, HasDerivAt (fun s => Real.log (w s) - 2 * Real.log (Ω s) - K * T s) d t ∧
      d ≤ 0 := by
  obtain ⟨r,v,d,hr,hv,_,hacc,_⟩ := h.slopes
  refine ⟨_, ((hr.log h.forward.ne').sub ((hv.log h.conformal.ne').const_mul 2)).sub
    (h.time.const_mul K), ?_⟩
  apply nonpos_of_mul_nonpos_left _ h.forward
  have he : (r / w t - 2 * (v / Ω t) - K * w t) * w t =
      r - 2 * v * w t / Ω t - K * w t ^ 2 := by
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.forward.ne']
    ring
  rw [he]
  exact sub_nonpos.mpr hacc

theorem barrier (h : ExitScalarAt T w Ω m K M t) :
    ∃ d : ℝ, HasDerivAt (fun s => -Real.log (m s) - K * T s) d t ∧ d ≤ 0 := by
  obtain ⟨r,v,d,_,_,hd,_,_,hm⟩ := h.slopes
  refine ⟨_, (hd.log h.inside.ne').neg.sub (h.time.const_mul K), ?_⟩
  apply nonpos_of_mul_nonpos_left _ h.inside
  rw [sub_mul, neg_mul, div_mul_cancel₀ _ h.inside.ne']
  linarith only [hm]

theorem conformal_upper (h : ExitScalarAt T w Ω m K M t) :
    ∃ d : ℝ, HasDerivAt (fun s => Ω s - K * T s) d t ∧ d ≤ 0 := by
  obtain ⟨_,_,_,_,hv,_,_,hΩ,_⟩ := h.slopes
  exact ⟨_,hv.sub (h.time.const_mul K),sub_nonpos.mpr (abs_le.mp hΩ).2⟩

theorem inverse_bound (h : ExitScalarAt T w Ω m K M t) (hK : 0 ≤ K)
    {W : ℝ} (hW : w t ≤ W * Ω t ^ 2) :
    ∃ d : ℝ, HasDerivAt (fun s => (Ω s)⁻¹ - (K * W) * s) d t ∧ d ≤ 0 := by
  obtain ⟨_,v,_,_,hv,_,_,hΩ,_⟩ := h.slopes
  refine ⟨_,(hv.inv h.conformal.ne').sub ((hasDerivAt_id' t).const_mul (K * W)), ?_⟩
  rw [mul_one, sub_nonpos, div_le_iff₀ (sq_pos_of_pos h.conformal)]
  rw [mul_assoc]
  exact (neg_le_abs v).trans (hΩ.trans (mul_le_mul_of_nonneg_left hW hK))

/-- A finite physical affine time cannot approach a zero of Ω, the marked
boundary, or an infinite temporal speed. Constants are allowed to depend
on the individual geodesic and the finite interval. -/
theorem uniform (hK : 0 ≤ K) (h : ∀ t ∈ Ico a b, ExitScalarAt T w Ω m K M t)
    (hab : a < b) :
    ∃ ε δ B : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < B ∧
      ∀ t ∈ Ico a b, ε ≤ Ω t ∧ δ ≤ m t ∧ w t ≤ B := by
  let W := Real.exp (Real.log (w a) - 2 * Real.log (Ω a) + K * (M - T a))
  let R := Ω a + K * (M - T a)
  let δ := Real.exp (Real.log (m a) - K * (M-T a))
  have ha : a ∈ Ico a b := left_mem_Ico.mpr hab
  have hW : 0 < W := Real.exp_pos _
  have hR : 0 < R := add_pos_of_pos_of_nonneg (h a ha).conformal
    (mul_nonneg hK (sub_nonneg.mpr (h a ha).top))
  have hδ : 0 < δ := Real.exp_pos _
  have hWmono := antitone_of_slope (convex_Ico a b) (fun t ht => (h t ht).log_speed)
  have hRmono := antitone_of_slope (convex_Ico a b) (fun t ht => (h t ht).conformal_upper)
  have hδmono := antitone_of_slope (convex_Ico a b) (fun t ht => (h t ht).barrier)
  have htime (t : ℝ) (ht : t ∈ Ico a b) := mul_le_mul_of_nonneg_left (h t ht).top hK
  have hWb (t : ℝ) (ht : t ∈ Ico a b) : w t ≤ W * Ω t ^ 2 := by
    have hpos := sq_pos_of_pos (h t ht).conformal
    rw [← div_le_iff₀ hpos]
    apply (Real.log_le_iff_le_exp (div_pos (h t ht).forward hpos)).mp
    rw [Real.log_div (h t ht).forward.ne' hpos.ne',Real.log_pow,Nat.cast_ofNat]
    linarith only [hWmono ha ht ht.1, htime t ht]
  let L := (Ω a)⁻¹ + K * W * (b-a)
  have hL : 0 < L := add_pos_of_pos_of_nonneg (inv_pos.mpr (h a ha).conformal)
    (mul_nonneg (mul_nonneg hK hW.le) (sub_nonneg.mpr hab.le))
  have hLmono := antitone_of_slope (convex_Ico a b)
    (fun t ht => (h t ht).inverse_bound hK (hWb t ht))
  refine ⟨L⁻¹,δ,W * R ^ 2,inv_pos.mpr hL,hδ,mul_pos hW (sq_pos_of_pos hR),?_⟩
  intro t ht
  refine ⟨?_,?_,?_⟩
  · apply (inv_le_comm₀ hL (h t ht).conformal).mpr
    unfold L
    linarith only [hLmono ha ht ht.1, mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hK hW.le)]
  · apply (Real.le_log_iff_exp_le (h t ht).inside).mp
    linarith only [hδmono ha ht ht.1, htime t ht]
  apply (hWb t ht).trans
  apply mul_le_mul_of_nonneg_left _ hW.le
  apply pow_le_pow_left₀ (h t ht).conformal.le _ 2
  unfold R
  linarith only [hRmono ha ht ht.1, htime t ht]

end ExitScalarAt
end Vacuum.Global
