module

public import Vacuum.Fixed.TransportEquivalence
import Mathlib.Tactic.Linarith

/-!
# Recovering the inverse coordinate from the actual chart

Inverse continuity follows from compactness. Interior derivatives,
including the equator, use the positive Jacobian of the ordinary
forward chart.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal.Change

def backHeight (r : Relabel) := Function.invFunOn r.F heights

structure MeridianMap (r : Relabel) : Prop where
  regular : r.Regular
  odd : r.Equivariant
  north : r.F 1 = 1

namespace MeridianMap
variable {r : Relabel} (h : MeridianMap r)
include h

theorem south : r.F (-1) = -1 := by rw [h.odd 1 (by norm_num),h.north,mul_one]

theorem bij : BijOn r.F heights heights := h.regular.bijective h.south h.north

theorem inverse : InvOn (backHeight r) r.F heights heights := h.bij.invOn_invFunOn

theorem maps : MapsTo (backHeight r) heights heights := h.bij.surjOn.mapsTo_invFunOn

theorem strip_maps : MapsTo (backHeight r) strip strip := by
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have he := h.inverse.2 ht'
  obtain ⟨ha,hb⟩ := h.maps ht'
  refine ⟨ha.lt_of_ne ?_,hb.lt_of_ne ?_⟩
  · intro hu
    rw [← hu,h.south] at he
    exact ht.1.ne he
  intro hu
  rw [hu,h.north] at he
  exact ht.2.ne' he

theorem cont : ContinuousOn (backHeight r) heights := by
  intro t ht U hU
  obtain ⟨V,hv,ho,hu⟩ := mem_nhds_iff.mp hU
  have hc : IsClosed (r.F '' (heights ∩ Vᶜ)) :=
    ((isCompact_Icc.inter_right ho.isClosed_compl).image_of_continuousOn
      (h.regular.cont.mono inter_subset_left)).isClosed
  have ht' : t ∈ (r.F '' (heights ∩ Vᶜ))ᶜ := by
    rintro ⟨x,⟨hx,hn⟩,rfl⟩
    exact hn ((h.inverse.1 hx) ▸ hu)
  change backHeight r ⁻¹' U ∈ 𝓝[heights] t
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds ht'),
    self_mem_nhdsWithin] with x hx hw
  apply hv
  by_contra hn
  exact hx ⟨_,⟨h.maps hw,hn⟩,h.inverse.2 hw⟩

theorem diff (t) (ht : t ∈ strip) : DifferentiableAt ℝ (backHeight r) t := by
  have hs := h.strip_maps ht
  refine (HasDerivAt.of_local_left_inverse (h.cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    (h.regular.derivative _ hs) (h.regular.orient _ hs).ne' ?_).differentiableAt
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hw
  exact h.inverse.2 hw

theorem reflect : Reflects (-1) (backHeight r) := by
  intro t ht
  rw [neg_one_mul]
  have hw := abs_le.mp ht
  have hn : -t ∈ heights := abs_le.mp (by rwa [abs_neg])
  have he := abs_le.mpr (h.maps hw)
  apply h.bij.injOn (h.maps hn) (abs_le.mp (by rwa [abs_neg]))
  rw [h.inverse.2 hn,h.odd _ he,h.inverse.2 hw,neg_one_mul]

theorem height : Height (backHeight r) := ⟨h.cont,h.maps,h.reflect⟩

theorem zero : backHeight r 0 = 0 := by
  have he := h.reflect 0 (by norm_num)
  rw [neg_zero] at he
  linarith

theorem increasing : StrictMonoOn (backHeight r) heights := by
  have hm : StrictMonoOn r.F heights := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := r.j) (convex_Icc _ _) h.regular.cont
    · rw [interior_Icc]
      exact fun t ht => (h.regular.derivative _ ht).hasDerivWithinAt
    rw [interior_Icc]
    exact h.regular.orient
  intro t ht s hs hu
  rw [← hm.lt_iff_lt (h.maps ht) (h.maps hs),h.inverse.2 ht,h.inverse.2 hs]
  exact hu

end MeridianMap
end Vacuum.Fixed.Zonal.Change
