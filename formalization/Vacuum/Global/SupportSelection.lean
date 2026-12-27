module

public import Vacuum.Global.LargestPast

/-!
# Choosing a spacelike support at a missing event

The local geometric input is a separation function on a small normal
neighborhood, with future timelike gradient at positive values. A
maximizer in the compact missing past gives a C³ level whose strict
past side already belongs to the comparison region.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] (M : Ambient X I)

/-- Positive along the local past side, decreasing in future causal
directions. The metric dual on the indicated chart is future timelike. -/
def Decreasing (L : X → ℝ) (x : X) : Prop :=
  ∃ i, x ∈ (M.base i).source ∧
    ContDiffAt ℝ 3 (L ∘ (M.base i).symm) (M.base i x) ∧
    ∃ w, (M.data i).timelike (M.base i x) w ∧ ∀ v,
      fderiv ℝ (L ∘ (M.base i).symm) (M.base i x) v =
        (M.data i).g (M.base i x) w v

def Support (V : Set X) (r : X) (L : X → ℝ) : Prop :=
  r ∉ V ∧ M.Decreasing L r ∧ ∀ᶠ x in 𝓝 r, L r < L x → x ∈ V

namespace DiamondOrder
variable {M} (R : M.DiamondOrder)

/-- A local separation test, independent of any comparison map,
comparison region, Cauchy surface or boundary. -/
def LocalDistances : Prop :=
  ∀ p, ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
    ∀ q ∈ W, M.Before p q → ∃ L : X → ℝ, ContinuousOn L W ∧ 0 < L p ∧
      (∀ x ∈ W, 0 < L x → R.rel x q ∧ M.Decreasing L x) ∧
      ∀ x ∈ W, ∀ y ∈ W, R.rel x y → 0 < L y → L y ≤ L x

variable {R} {V : Set X}

theorem LocalDistances.support [T2Space X] (h : R.LocalDistances)
    (hk : ∀ q, IsCompact (R.missing V q)) (hne : V ≠ univ) :
    ∃ r L, R.First V r ∧ M.Support V r L := by
  obtain ⟨p,hp⟩ := first hk hne
  obtain ⟨W,hW,hpw,hq⟩ := h p
  obtain ⟨q,hqw,hb,hsub⟩ := hp.future_anchor hk hW hpw
  obtain ⟨L,hL,hpos,ht,hle⟩ := hq q hqw hb
  have hpm : p ∈ R.missing V q := ⟨R.contains hb.link,hp.1⟩
  obtain ⟨z,hz,hmax⟩ := (hk q).exists_isMaxOn ⟨p,hpm⟩ (hL.mono hsub)
  have hK : IsCompact (R.missing V q ∩ L ⁻¹' Ici (L z)) :=
    (hk q).of_isClosed_subset ((hk q).isClosed.isClosed_le
      (continuousOn_const (c := L z)) (hL.mono hsub)) inter_subset_left
  obtain ⟨r,⟨hr,hzr⟩,hmin⟩ := R.minimum hK ⟨z,hz,le_rfl⟩
  have hpr := (hpos.trans_le (hmax hpm)).trans_le (show L z ≤ L r from hzr)
  refine ⟨r,L,⟨hr.2,?_⟩,hr.2,(ht r (hsub hr) hpr).2,?_⟩
  · intro x hx
    have hxq : x ∈ R.missing V q := ⟨R.trans hx.1 hr.1,hx.2⟩
    exact hmin x ⟨hxq,le_trans (show L z ≤ L r from hzr)
      (hle x (hsub hxq) r (hsub hr) hx.1 hpr)⟩ hx.1
  filter_upwards [hW.mem_nhds (hsub hr)] with x hx hlt
  by_contra hno
  exact hlt.not_ge ((hmax (show x ∈ R.missing V q from
    ⟨(ht x hx (hpr.trans hlt)).1,hno⟩)).trans (show L z ≤ L r from hzr))

end DiamondOrder
end Vacuum.Global.Ambient
