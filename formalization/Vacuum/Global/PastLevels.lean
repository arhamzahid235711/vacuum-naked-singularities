module

public import Vacuum.Global.RefinedOrder

/-!
# Selecting a supporting level without a global distance function

Only a radial family of future timelike anchors is needed. No comparison
of the causal order with a geodesic distance or normal-coordinate order
is an assumption. The auxiliary order supplies monotonicity in the small
diamonds used to choose a minimal maximizer.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] (M : Ambient X I)

def PastLevels : Prop :=
  ∀ p, ∃ W, IsOpen W ∧ p ∈ W ∧
    ∃ᶠ q in 𝓝 p, ∃ L, M.LocalLevel W L ∧ 0 < L p ∧
      ∀ x ∈ W, 0 < L x → M.Link x q

variable {M} {R : M.DiamondOrder} {V : Set X} [T2Space X]

theorem PastLevels.support (h : M.PastLevels)
    (hk : ∀ q, IsCompact (R.refined.missing V q)) (hne : V ≠ univ) :
    ∃ r L, R.refined.First V r ∧ M.Support V r L := by
  obtain ⟨p,hp⟩ := DiamondOrder.first hk hne
  obtain ⟨W,hW,hw,hq⟩ := h p
  obtain ⟨O,hO,ho,hsub,hsmall⟩ := R.shrink hW hw
  obtain ⟨q,⟨L,hl,hpos,hlink⟩,hq'⟩ := (hq.and_eventually (hp.localize hk hO ho)).exists
  have hqW := hq'.trans hsub
  have hpm : p ∈ R.refined.missing V q := ⟨R.refined.contains (hlink _ hw hpos),hp.1⟩
  obtain ⟨z,hz,hmax⟩ := (hk q).exists_isMaxOn ⟨p,hpm⟩ (hl.2.1.mono hqW)
  have hK : IsCompact (R.refined.missing V q ∩ L ⁻¹' Ici (L z)) :=
    (hk q).of_isClosed_subset ((hk q).isClosed.isClosed_le
      (continuousOn_const (c := L z)) (hl.2.1.mono hqW)) inter_subset_left
  obtain ⟨r,⟨hr,hzr⟩,hmin⟩ := R.refined.minimum hK ⟨z,hz,le_rfl⟩
  have hpr := (hpos.trans_le (hmax hpm)).trans_le (show L z ≤ L r from hzr)
  refine ⟨r,L,⟨hr.2,?_⟩,hr.2,hl.2.2 _ (hqW hr) hpr,?_⟩
  · intro x hx
    have hxq : x ∈ R.refined.missing V q := ⟨R.refined.trans hx.1 hr.1,hx.2⟩
    have hle := hx.1.2 W L hl (hsmall _ (hq' hxq) _ (hq' hr)) hpr
    exact hmin x ⟨hxq,le_trans (show L z ≤ L r from hzr) hle⟩ hx.1
  filter_upwards [hW.mem_nhds (hqW hr)] with x hx hlt
  by_contra hno
  have hm : x ∈ R.refined.missing V q :=
    ⟨R.refined.contains (hlink _ hx (hpr.trans hlt)),hno⟩
  exact hlt.not_ge ((hmax hm).trans (show L z ≤ L r from hzr))

end Vacuum.Global.Ambient
