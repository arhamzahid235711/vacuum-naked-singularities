module

public import Vacuum.Global.ChronologicalBox

/-!
# Closed causal relation from compact diamonds

The local chronological boxes close individual past and future sets.
Taking later test points approaching the second event then closes the
full relation. This avoids an extra causal simplicity hypothesis.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Ambient

variable {X I : Type*} [TopologicalSpace X] {M : Ambient X I} {x y : X}

theorem Before.left_near (h : M.Before x y) : ∀ᶠ z in 𝓝 x, M.Before z y :=
  ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually h.open_pair)

theorem Before.right_near (h : M.Before x y) : ∀ᶠ z in 𝓝 y, M.Before x z :=
  ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually h.open_pair)

theorem before_frequently (M : Ambient X I) (x : X) :
    ∃ᶠ y in 𝓝 x, M.Before x y := by
  intro h
  obtain ⟨_,_,y,hy,_,hb⟩ := M.box x h
  exact hy hb

namespace DiamondOrder
variable [T2Space X] (R : M.DiamondOrder)

theorem past_closed (y : X) : IsClosed {x | R.rel x y} := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  obtain ⟨a,_,_,_,ha,_⟩ := M.box x (univ_mem (f := 𝓝 x))
  have hfreq : ∃ᶠ z in 𝓝 x, R.rel a z ∧ R.rel z y :=
    (hx.and_eventually ha.right_near).mono fun _ h => ⟨R.contains h.2.link,h.1⟩
  exact ((R.compact a y).isClosed.mem_of_frequently_of_tendsto hfreq tendsto_id).2

theorem future_closed (x : X) : IsClosed {y | R.rel x y} := by
  apply isClosed_iff_frequently.mpr
  intro y hy
  obtain ⟨_,_,b,_,_,hb⟩ := M.box y (univ_mem (f := 𝓝 y))
  have hfreq : ∃ᶠ z in 𝓝 y, R.rel x z ∧ R.rel z b :=
    (hy.and_eventually hb.left_near).mono fun _ h => ⟨h.1,R.contains h.2.link⟩
  exact ((R.compact x b).isClosed.mem_of_frequently_of_tendsto hfreq tendsto_id).1

theorem closed : IsClosed {p : X × X | R.rel p.1 p.2} := by
  apply isClosed_iff_frequently.mpr
  rintro ⟨x,y⟩ h
  apply (R.future_closed x).mem_of_frequently_of_tendsto _ (tendsto_id (x := 𝓝 y))
  apply (M.before_frequently y).mono
  intro z hz
  apply (R.past_closed z).mem_of_frequently_of_tendsto _ (continuousAt_fst (p := (x,y))).tendsto
  exact (h.and_eventually ((continuousAt_snd (p := (x,y))).tendsto.eventually hz.left_near)).mono
    fun _ hp => R.trans hp.1 (R.contains hp.2.link)

theorem limit {α : Type*} {l : Filter α} [NeBot l] {u v : α → X}
    (h : ∀ᶠ n in l, R.rel (u n) (v n)) (hu : Tendsto u l (𝓝 x))
    (hv : Tendsto v l (𝓝 y)) : R.rel x y :=
  R.closed.mem_of_tendsto (hu.prodMk_nhds hv) h

end DiamondOrder
end Vacuum.Global.Ambient
