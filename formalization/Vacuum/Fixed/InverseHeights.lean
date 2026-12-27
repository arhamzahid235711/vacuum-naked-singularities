module

public import Vacuum.Fixed.ActingMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The reverse height from the same measured square

There is no order-k assumption on the forward map. Its low
regularity and the inverse identity suffice to control the
derivative by the same regular factors.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal.Change

variable {m k : ℕ} {a : Axis k} {r : Relabel} {d e c : ℝ → ℝ} {p w : Fields k}

theorem Factors.upper_slope (h : Factors m a d e c) (h₁ : a.F 1 = 1)
    (t : ℝ) (ht : t ∈ strip) : deriv a.F t ≤ 3 := by
  by_cases hz : t = 0
  · subst t
    apply le_of_tendsto (a.regular 0 ht).hasDerivAt.tendsto_slope_zero
    have hw : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ heights :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    filter_upwards [hw,self_mem_nhdsWithin] with t hs hn
    rw [zero_add,a.zero,sub_zero,smul_eq_mul]
    exact (h.quotient h₁ hs hn).2.trans (by norm_num)
  obtain ⟨hu,_⟩ := h.quotient h₁ (Ioo_subset_Icc_self ht) hz
  have hp : 0 < t⁻¹*a.F t := lt_of_lt_of_le (by norm_num) hu
  apply le_of_mul_le_mul_left _ hp
  rw [mul_assoc _ _ (deriv a.F t),h.derivative t ht,inv_mul_cancel_left₀ hz]
  linarith only [hu,(h.slope.bounds _ (Ioo_subset_Icc_self ht)).2]

structure Reverse {k : ℕ} (m : ℕ) (a : Axis k) (r : Relabel)
    (d e c : ℝ → ℝ) (p w : Fields k) : Prop where
  regular : r.Regular
  equivariant : r.Equivariant
  right : r.F 1 = 1
  inverse : LeftInvOn a.F r.F heights
  factors : Factors m a d e c
  direct : Symbol m a p w (principal d e c)

namespace Reverse
variable (h : Reverse m a r d e c p w)
include h

theorem other : LeftInvOn r.F a.F heights :=
  right_inverse h.regular h.equivariant h.right h.inverse

theorem height : Height r.F :=
  ⟨h.regular.cont,h.regular.maps,h.equivariant⟩

theorem derivative (t) (ht : t ∈ strip) :
    deriv a.F (r.F t) * r.j t = 1 := by
  have hu := (a.regular _ (h.regular.open_maps ht)).hasDerivAt.comp t (h.regular.derivative t ht)
  have he : (fun t => t) =ᶠ[𝓝 t] a.F ∘ r.F :=
    eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (fun _ hw => (h.inverse hw).symm)
  exact (hu.congr_of_eventuallyEq he).unique (hasDerivAt_id' t)

theorem map : SlopeMap r.F := by
  refine ⟨h.regular.cont,h.regular.maps,?_,h.right,
    fun t ht => (h.regular.derivative t ht).differentiableAt,?_⟩
  · rw [h.equivariant 1 (by norm_num),h.right,mul_one]
  intro t ht
  rw [(h.regular.derivative t ht).deriv]
  have hs := h.factors.upper_slope h.direct.north _ (h.regular.open_maps ht)
  have hu := mul_le_mul_of_nonneg_right hs (h.regular.orient _ ht).le
  linarith only [hu,h.derivative t ht]

theorem ratio (t) (ht : t ∈ strip) : r.F t * r.j t = t * (d (r.F t))⁻¹ := by
  have hd : 0 < d (r.F t) := lt_of_lt_of_le (by norm_num)
    (h.factors.slope.bounds _ (h.regular.maps (Ioo_subset_Icc_self ht))).1
  have hu := h.factors.derivative _ (h.regular.open_maps ht)
  rw [h.inverse (Ioo_subset_Icc_self ht)] at hu
  rw [← div_eq_mul_inv,eq_div_iff hd.ne',mul_right_comm,← hu,mul_assoc,h.derivative t ht,mul_one]

end Reverse
end Vacuum.Fixed.Zonal.Change
