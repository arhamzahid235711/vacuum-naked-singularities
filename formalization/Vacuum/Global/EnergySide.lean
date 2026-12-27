module

public import Vacuum.Global.EnergyZero

/-!
# Zero energy on the isometric side

The connection and Riemann tensor agreements are consequences of the
local isometry on the open side, with no independent curvature data.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

variable {M N : Lorentz} {p x U : Vec} {H T T' : Vec → Vec} {L : Vec → ℝ}

namespace Comparison
variable {C : Comparison}

theorem known (hj : ChartIsometry C.M C.N T T' H x)
    (hΦ : C.Φ =ᶠ[𝓝 x] H) (hJ : C.J =ᶠ[𝓝 x] fderiv ℝ H) :
    energy C.a C.q x = 0 := by
  have he := hj.jets.self_of_nhds
  have h₁ (v) : C.A v x = 0 := by
    rw [A,firstGap,D_congr hΦ,hJ.self_of_nhds]
    exact sub_self _
  have h₂ (v z) : C.K v z x = 0 := by
    rw [K,secondGap,D_congr hJ,hΦ.self_of_nhds,D_congr hΦ,hJ.self_of_nhds]
    exact sub_eq_zero.mpr (he.connection v z)
  have h₃ (v z a b) : C.Q x v z a b = 0 := by
    rw [Q,tensorGap,hΦ.self_of_nhds,hJ.self_of_nhds,Lorentz.rm,Lorentz.rm,hj.curvature]
    exact sub_eq_zero.mpr (he.metric_at _ _).symm
  have ha (i) : C.a i x = 0 := by
    rcases i with ⟨i,j⟩ | ⟨⟨i,k⟩,j⟩
    · exact congrFun (h₁ (axis i)) j
    · exact congrFun (h₂ (axis i) (axis k)) j
  have hq (k i j) : C.q k i j x = 0 := h₃ _ _ _ _
  simp [energy,transportEnergy,waveEnergy,fieldEnergy,ha,hq]

theorem side (h : C.Local p) (hl : ContDiffAt ℝ 1 L p)
    (hh : ∀ᶠ y in 𝓝 p, L p < L y → IsometryJet (orientedData C.M T) (orientedData C.N T') H y)
    (he : ∀ᶠ y in 𝓝 p, L p < L y → C.Φ y = H y ∧ C.J y = fderiv ℝ H y) :
    ∀ᶠ x in 𝓝 p, L p < L x → energy C.a C.q x = 0 := by
  filter_upwards [h.gauge,hh.eventually_nhds,he.eventually_nhds,
    hl.eventually (by norm_num)] with x hx hj hg hr hside
  have hu := hr.continuousAt.eventually (eventually_gt_nhds hside)
  have hv := (hg.and hu).mono fun _ hy => hy.1 hy.2
  have hΦ : C.Φ =ᶠ[𝓝 x] H := hv.mono fun _ hy => hy.1
  have hJ : C.J =ᶠ[𝓝 x] fderiv ℝ H := hv.mono fun _ hy => hy.2
  have hy : H x ∈ C.N.domain := hΦ.self_of_nhds ▸ hx.tgt
  exact known (T := T) (T' := T') ⟨hx.src,hy,(hj.and hu).mono fun _ hy => hy.1 hy.2⟩ hΦ hJ

theorem metric (h : C.Local p) (hm : C.M.IsVacuum) (hn : C.N.IsVacuum)
    (hl : ContDiffAt ℝ 1 L p) (hu : D C.U L p < 0) (he : D (column C.F 0 p) L p < 0)
    (hz : ∀ i : Fin 4, i ≠ 0 → D (column C.F i p) L p = 0)
    (hh : ∀ᶠ y in 𝓝 p, L p < L y → IsometryJet (orientedData C.M T) (orientedData C.N T') H y)
    (hs : ∀ᶠ y in 𝓝 p, L p < L y → C.Φ y = H y ∧ C.J y = fderiv ℝ H y) :
    ∀ᶠ x in 𝓝 p, ∀ u v, C.M.g x u v =
      C.N.g (C.Φ x) (fderiv ℝ C.Φ x u) (fderiv ℝ C.Φ x v) := by
  have hzero := (h.dynamics hm hn).unique hl hu he hz (side h hl hh hs)
  filter_upwards [hzero,h.gauge] with x hx hg u v
  rw [C.first_zero x hx,hg.iso]

end Comparison
end Vacuum.Global.Restart
