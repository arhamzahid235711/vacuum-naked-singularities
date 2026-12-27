module

public import Vacuum.Global.AffineBounds

/-!
# A finite timelike arc cannot leave through conformal infinity (MS-R3)

Here the parameter belongs to the ambient arc. In particular the physical
curve need not be affine. A uniform cone bound on its physical covariant
acceleration will give the linear term K w. The trace part of the conformal
connection adds K Ω. The sign of Ω' lets us use log (1 + w / Ω) to absorb
both terms.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

structure TimelikeScalarAt (T w Ω : ℝ → ℝ) (K M t : ℝ) : Prop where
  top : T t ≤ M
  forward : 0 < w t
  conformal : 0 < Ω t
  time : HasDerivAt T (w t) t
  slopes : ∃ r v : ℝ, HasDerivAt w r t ∧ HasDerivAt Ω v t ∧
    -K * w t ≤ v ∧ v ≤ 0 ∧ r - 2 * v * w t / Ω t ≤ K * (w t ^ 2 + w t + Ω t)

namespace TimelikeScalarAt
variable {T w Ω : ℝ → ℝ} {K M a b t : ℝ}

theorem log_speed (h : TimelikeScalarAt T w Ω K M t) (hK : 0 ≤ K) :
    ∃ d : ℝ, HasDerivAt (fun s => Real.log (1 + w s / Ω s) - K * (s + T s)) d t ∧
      d ≤ 0 := by
  obtain ⟨r,v,hr,hv,_,hneg,hacc⟩ := h.slopes
  have hw := h.forward
  have hΩ := h.conformal
  have hp : 0 < 1 + w t / Ω t := by positivity
  refine ⟨_,(((hr.fun_div hv hΩ.ne').const_add 1).log hp.ne').sub
    (((hasDerivAt_id' t).add h.time).const_mul K), ?_⟩
  rw [sub_nonpos, div_le_iff₀ hp]
  have he : K * (1 + w t) * (1 + w t / Ω t) =
      K * (1 + w t) * (Ω t + w t) / Ω t := by field_simp
  rw [he, div_le_div_iff₀ (sq_pos_of_pos hΩ) hΩ, sq, ← mul_assoc, mul_le_mul_iff_left₀ hΩ]
  have hd : r - K * (w t ^ 2 + w t + Ω t) ≤ 2 * v * w t / Ω t := by linarith
  rw [le_div_iff₀ hΩ] at hd
  linarith only [hd, mul_nonpos_of_nonpos_of_nonneg hneg hw.le,
    mul_nonneg (mul_nonneg hK hw.le) (sq_nonneg (Ω t))]

theorem log_conformal (h : TimelikeScalarAt T w Ω K M t) (hK : 0 ≤ K)
    {B : ℝ} (hB : 1 + w t / Ω t ≤ B) :
    ∃ d : ℝ, HasDerivAt (fun s => -Real.log (Ω s) - K * B * s) d t ∧ d ≤ 0 := by
  obtain ⟨_,v,_,hv,hv0,_,_⟩ := h.slopes
  refine ⟨_, (hv.log h.conformal.ne').neg.sub ((hasDerivAt_id' t).const_mul (K * B)), ?_⟩
  rw [mul_one, sub_nonpos, ← neg_div, div_le_iff₀ h.conformal]
  have hd : w t ≤ B * Ω t := (div_le_iff₀ h.conformal).mp (by linarith)
  linarith only [hv0, mul_le_mul_of_nonneg_left hd hK]

theorem uniform (hK : 0 ≤ K) (h : ∀ t ∈ Ico a b, TimelikeScalarAt T w Ω K M t)
    (hab : a < b) : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico a b, δ ≤ Ω t := by
  let B := Real.exp (Real.log (1 + w a / Ω a) + K * ((b+M) - (a+T a)))
  have ha : a ∈ Ico a b := left_mem_Ico.mpr hab
  have hB : 0 < B := Real.exp_pos _
  have hmono := antitone_of_slope (convex_Ico a b) (fun t ht => (h t ht).log_speed hK)
  have hbound (t : ℝ) (ht : t ∈ Ico a b) : 1 + w t / Ω t ≤ B := by
    have hpos := div_pos (h t ht).forward (h t ht).conformal
    apply (Real.log_le_iff_le_exp (add_pos one_pos hpos)).mp
    linarith only [hmono ha ht ht.1, mul_le_mul_of_nonneg_left (add_le_add ht.2.le (h t ht).top) hK]
  have hΩ := antitone_of_slope (convex_Ico a b)
    (fun t ht => (h t ht).log_conformal hK (hbound t ht))
  refine ⟨Real.exp (Real.log (Ω a) - K * B * (b-a)),Real.exp_pos _,?_⟩
  intro t ht
  apply (Real.le_log_iff_exp_le (h t ht).conformal).mp
  linarith only [hΩ ha ht ht.1, mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hK hB.le)]

theorem tail (hK : 0 ≤ K) (h : ∀ᶠ t in 𝓝[<] b, TimelikeScalarAt T w Ω K M t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[<] b, δ ≤ Ω t := by
  obtain ⟨a,hab,ha⟩ := (nhdsLT_basis_Ico b).eventually_iff.mp h
  obtain ⟨δ,hδ,hd⟩ := uniform hK ha hab
  exact ⟨δ,hδ,(nhdsLT_basis_Ico b).eventually_iff.mpr ⟨a,hab,hd⟩⟩

end TimelikeScalarAt
end Vacuum.Global
