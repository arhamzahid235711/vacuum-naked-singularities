module

public import Vacuum.Global.EscapingPast
public import Vacuum.Global.CausalMinimum

/-!
# Attached pasts are relatively compact

Only the pasts of a neighborhood of each individual marked point
need to be bounded in advance. This is a local collar estimate. If
the past of some interior event escaped all compact sets, the preceding
chain argument and past endpoints would reach a marked point still
approached by escaping pasts.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Global.Ambient.DiamondOrder

variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {M : Ambient X I} (R : M.DiamondOrder)

def BoundedCollar (a : X → B) (m : Set B) : Prop :=
  ∀ b ∈ m, ∃ U ∈ 𝓝 b, ∃ K : Set B, IsCompact K ∧
    ∀ x, a x ∈ U → ∀ y, R.rel y x → a y ∈ K

/-- Normalized timelike strip below the common graph. The coordinate
z ranges from 0 to 1 after a constant rescaling. The collar time t
bounds spatial radius from above. No transversality at the axis or
uniform collar width is required here. -/
structure LowerStrip (a : X → B) (m : Set B) (E : Type*) [MetricSpace E] where
  point : ℝ × E → B
  axis : E
  cont : ContinuousOn point (Icc 0 1 ×ˢ univ)
  chart : Set X
  time : X → ℝ
  near : ∀ b ∈ m, ∃ U ∈ 𝓝 b, ∃ T : ℝ, ∀ x, a x ∈ U → x ∈ chart ∧ time x ≤ T
  bound : ∀ x ∈ chart, ∃ z ∈ Icc (0:ℝ) 1, ∃ p, point (z,p) = a x ∧ dist p axis ≤ time x
  past : ∀ x ∈ chart, ∀ y, R.rel y x → y ∈ chart ∧ time y ≤ time x

variable {R} {a : X → B} {m : Set B}

theorem LowerStrip.bounded {E : Type*} [MetricSpace E] [ProperSpace E]
    (D : R.LowerStrip a m E) : R.BoundedCollar a m := by
  intro b hb
  obtain ⟨U,hU,T,hT⟩ := D.near b hb
  refine ⟨U,hU,D.point '' (Icc 0 1 ×ˢ closedBall D.axis T),
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (D.cont.mono fun _ h => ⟨h.1,mem_univ _⟩),?_⟩
  intro x hx y hy
  obtain ⟨hx',ht⟩ := hT x hx
  obtain ⟨hy',ht'⟩ := D.past x hx' y hy
  obtain ⟨z,hz,p,he,hp⟩ := D.bound y hy'
  exact ⟨(z,p),⟨hz,mem_closedBall.mpr (hp.trans (ht'.trans ht))⟩,he⟩

theorem BoundedCollar.near (h : R.BoundedCollar a m) (ha : Continuous a) {b : B} (hb : b ∈ m) :
    ∃ U ∈ 𝓝 b, ∀ x, a x ∈ U → ¬ R.EscapingPast a x := by
  obtain ⟨U,hU,K,hK,hp⟩ := h b hb
  refine ⟨interior U,interior_mem_nhds.mpr hU,?_⟩
  intro x hx he
  obtain ⟨u,v,hu,hv,hr⟩ := he
  obtain ⟨n,hn,hout⟩ :=
    (((ha.continuousAt.tendsto.comp hu).eventually (mem_interior_iff_mem_nhds.mp hx)).and
      (hv K hK)).exists
  exact hout (hp _ hn _ (hr n))

variable [T2Space X] [SecondCountableTopology X]

theorem BoundedCollar.no_escape (hc : R.BoundedCollar a m) (H : R.Realized)
    (ha : Continuous a) (hp : R.Ends a m) (x : X) : ¬ R.EscapingPast a x := by
  let : WeaklyLocallyCompactSpace X := M.local_compact
  intro he
  obtain ⟨p,he',hr,hbad⟩ := he.chain H ha
  obtain ⟨b,hb,hlim⟩ := hp.chain H hr he'.no_limit
  obtain ⟨U,hU,hn⟩ := hc.near ha hb
  obtain ⟨n,hin⟩ := (hlim.eventually hU).exists
  exact hn _ hin (hbad n)

variable [WeaklyLocallyCompactSpace B] [SigmaCompactSpace B]

theorem BoundedCollar.containment (hc : R.BoundedCollar a m) (H : R.Realized)
    (ha : Continuous a) (hp : R.Ends a m) (y : X) :
    ∃ K : Set B, IsCompact K ∧ ∀ x, R.rel x y → a x ∈ K := by
  let K := CompactExhaustion.choice B
  by_contra hn
  have he (n : ℕ) : ∃ x, R.rel x y ∧ a x ∉ K n := by
    by_contra hno
    exact hn ⟨K n,K.isCompact n,fun x hx => by
      by_contra h'
      exact hno ⟨x,hx,h'⟩⟩
  choose v hv hK using he
  exact hc.no_escape H ha hp y ⟨fun _ => y,v,tendsto_const_nhds,
    Escapes.of_exhaustion K hK,hv⟩

theorem BoundedCollar.histories [T2Space B] (hc : R.BoundedCollar a m) (H : R.Realized)
    (ha : IsEmbedding a) (hp : R.Ends a m) :
    M.Histories a :=
  histories_of_containment (R := R.rel) M ha (fun _ _ => R.contains) (fun _ _ _ => R.trans)
    R.past_closed (hc.containment H ha.continuous hp) R.minimum

end Vacuum.Global.Ambient.DiamondOrder
