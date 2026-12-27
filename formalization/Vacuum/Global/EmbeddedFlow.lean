module

public import Vacuum.Global.FiniteFlow

/-!
# One embedded timelike neighborhood of the entire noncompact cone

A continuous extension of the label separates distant parts of
the flow. Near time zero over each finite label, rule out collisions
with all points of no larger proper time and radius at most two
greater. Surjectivity onto a globally uniform strip is unnecessary.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace Vacuum.Global.Cone

variable {X B E : Type*} [TopologicalSpace X] [TopologicalSpace B] [NormedAddCommGroup E]
  {a : X → B} {f : Half E → B}

namespace Flow
variable (F : Flow f)
include F

theorem local_compact [ProperSpace E] [WeaklyLocallyCompactSpace X] (ha : IsOpenEmbedding a)
    (hd : ∀ q, q ∈ range a ∨ q ∈ range (base f)) : WeaklyLocallyCompactSpace B := by
  constructor
  intro q
  rcases hd q with ⟨x,rfl⟩|⟨x,rfl⟩
  · obtain ⟨K,hK,hk⟩ := exists_compact_mem_nhds x
    exact ⟨a '' K,hK.image ha.continuous,ha.map_nhds_eq x ▸ image_mem_map hk⟩
  obtain ⟨e,he,hh⟩ := F.chart x
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds he)
  have hv : e '' closedBall (toCone x) r ∈ 𝓝 (e (toCone x)) :=
    e.map_nhds_eq he ▸ image_mem_map (closedBall_mem_nhds _ hr)
  exact ⟨_,(isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono hb),
    (show e (toCone x) = base f x from hh.self_of_nhds.symm) ▸ hv⟩

variable [T2Space B] [ProperSpace E]

theorem excludes (x : E) :
    ∀ᶠ z in 𝓝 (toCone x), ∀ q : Half E, q.1 ≤ z.1 → ‖q.2‖ ≤ ‖z.2‖+2 →
      f z = f q → z = q := by
  obtain ⟨h,hh,hi⟩ := F.finite (‖x‖+3)
  have hc : Continuous (fun z : Half E => (z.1:ℝ)) :=
    NNReal.continuous_coe.comp continuous_fst
  have ht : (toCone x).1.toReal < h := hh
  have hx : ‖(toCone x).2‖ < ‖x‖+1 := by change ‖x‖ < _; linarith
  filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds ht),
    continuous_snd.norm.continuousAt.eventually (eventually_lt_nhds hx)] with z hz hz'
  intro q hq hq' he
  exact hi (mem_block.mpr ⟨hz.le,by linarith⟩) (mem_block.mpr
    ⟨(NNReal.coe_le_coe.mpr hq).trans hz.le,by linarith⟩) he

theorem single [NormalSpace B] :
    ∃ W, IsOpen W ∧ (∀ x, toCone x ∈ W) ∧ InjOn f W ∧
      ∀ z ∈ W, map f (𝓝 z) = 𝓝 (f z) := by
  obtain ⟨t,ht⟩ := ContinuousMap.exists_extension' F.closed
    (⟨fun x : E => ‖x‖,continuous_norm⟩ : C(E,ℝ))
  let W := {z : Half E | map f (𝓝 z) = 𝓝 (f z) ∧ |t (f z) - ‖z.2‖| < 1 ∧
    ∀ q : Half E, q.1 ≤ z.1 → ‖q.2‖ ≤ ‖z.2‖+2 → f z = f q → z = q}
  refine ⟨interior W,isOpen_interior,?_,?_,fun _ hz => (interior_subset hz).1⟩
  · intro x
    have ht' : t (f (toCone x)) = ‖x‖ := congrFun ht x
    have h₀ : |t (f (toCone x)) - ‖(toCone x).2‖| < 1 := by rw [ht']; simp [toCone]
    have hc : ContinuousAt (fun z => |t (f z) - ‖z.2‖|) (toCone x) :=
      ((t.continuous.continuousAt.comp (F.continuous _)).sub continuous_snd.norm.continuousAt).abs
    exact mem_interior_iff_mem_nhds.mpr ((F.local_open x).and
      ((hc.eventually (eventually_lt_nhds h₀)).and (F.excludes x)))
  intro p hp q hq he
  obtain ⟨_,hp',hi⟩ := interior_subset hp
  obtain ⟨_,hq',hj⟩ := interior_subset hq
  rw [he] at hp'
  rcases le_total p.1 q.1 with h|h
  · exact (hj p h (by linarith [abs_lt.mp hp',abs_lt.mp hq']) he.symm).symm
  exact hi q h (by linarith [abs_lt.mp hp',abs_lt.mp hq']) he

theorem embedded [NormalSpace B] :
    ∃ e : OpenPartialHomeomorph (Half E) B, (∀ x, toCone x ∈ e.source) ∧ (⇑e) = f := by
  obtain ⟨W,ho,hs,hi,hm⟩ := F.single
  have hc : ContinuousOn f W := fun z hz =>
    (show ContinuousAt f z from (hm z hz).le).continuousWithinAt
  have hu : IsOpenMap (W.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    intro z
    change 𝓝 (f z.val) ≤ map (f ∘ (Subtype.val : W → Half E)) (𝓝 z)
    rw [← map_map,ho.isOpenEmbedding_subtypeVal.map_nhds_eq,hm _ z.property]
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f W) hc hu ho,
    hs,rfl⟩

end Flow
end Vacuum.Global.Cone
