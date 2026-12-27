module

public import Vacuum.Global.MetricPaths

/-!
# Compact containment from the timelike endpoint hypothesis alone

If arbitrarily nearby pasts escape every compact set, every strict
successor has the same property. Push an escaping causal chain a
distance tending to zero into its strict future, choosing the later
events first. A timelike chain through the new sequence has no interior
endpoint, so it reaches the marked boundary.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Global.Ambient

variable {X I B : Type*} [TopologicalSpace B]

section Metric
variable [MetricSpace X] {M : Ambient X I} {p : ℕ → X}

theorem SymbolsC3.push_chain (h : M.SymbolsC3) (R : M.DiamondOrder)
    (hp : ∀ n, M.Link (p (n+1)) (p n)) :
    ∃ q : ℕ → X, (∀ n, M.Before (p n) (q n)) ∧ (∀ n, M.StrictPath (q (n+1)) (q n)) ∧
      Tendsto (fun n => dist (q n) (p n)) atTop (𝓝 0) := by
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  let E (n : ℕ) := {z : X // M.Before (p n) z ∧ dist z (p n) < ε n}
  obtain ⟨y,hy,hy'⟩ := ((M.before_frequently (p 0)).and_eventually
    (eventually_mem_set.mpr (ball_mem_nhds (p 0) (hε 0)))).exists
  have hs (n : ℕ) (z : E n) : ∃ w : E (n+1), M.StrictPath w.val z.val := by
    have hu := h.push R (hp n) (.single z.property.1)
    obtain ⟨u,hu',hd,hh⟩ := ((M.before_frequently (p (n+1))).and_eventually
      ((eventually_mem_set.mpr (ball_mem_nhds (p (n+1)) (hε _))).and
        (StrictPath.open_left hu))).exists
    exact ⟨⟨u,hu',hd⟩,hh⟩
  choose F hF using hs
  let q := Nat.rec (motive := E) ⟨y,hy,hy'⟩ F
  exact ⟨fun n => (q n).val,fun n => (q n).property.1,fun n => hF n (q n),
    squeeze_zero (fun _ => dist_nonneg) (fun n => (q n).property.2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

end Metric

variable [TopologicalSpace X] {M : Ambient X I} {R : M.DiamondOrder}
  {a : X → B} {m : Set B} {x y : X}

theorem DiamondOrder.EscapingPast.future (h : R.EscapingPast a x) (hy : M.Before x y) :
    R.EscapingPast a y := by
  obtain ⟨u,v,hu,hv,hr⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually hy.left_near)
  exact ⟨fun _ => y,fun n => v (n+N),tendsto_const_nhds,
    hv.comp (tendsto_add_atTop_nat N),
    fun n => R.trans (hr _) (R.contains (hN (n+N) (Nat.le_add_left _ _)).link)⟩

variable [T2Space X] [SecondCountableTopology X]

theorem SymbolsC3.no_escape (h : M.SymbolsC3) (R : M.DiamondOrder)
    (ha : Continuous a) (hp : M.PastEndpoints a m) (hb : (h.causal R).BoundedCollar a m)
    (x : X) : ¬ (h.causal R).EscapingPast a x := by
  let : WeaklyLocallyCompactSpace X := M.local_compact
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  intro he
  obtain ⟨p,he',hr,hbad⟩ := he.chain (h.realized R) ha
  obtain ⟨q,hq,hs,hd⟩ := h.push_chain R (p := p) hr
  obtain ⟨γ,τ,hγ,ht,hg⟩ := StrictPath.chain hs
  have hn : ¬ ∃ z, Tendsto γ atBot (𝓝 z) := by
    rintro ⟨z,hz⟩
    have hlim : Tendsto q atTop (𝓝 z) := (hz.comp ht).congr' (Eventually.of_forall hg)
    exact he'.no_limit ⟨z,tendsto_of_tendsto_of_dist hlim hd⟩
  obtain ⟨b,hb',hlim⟩ := hp γ hγ hn
  obtain ⟨U,hU,hu⟩ := hb.near ha hb'
  obtain ⟨n,hh⟩ := ((hlim.comp ht).eventually hU).exists
  have hm : a (q n) ∈ U := by rw [← hg n]; exact hh
  exact hu _ hm ((hbad n).future (hq n))

theorem SymbolsC3.pasts [WeaklyLocallyCompactSpace B] [SigmaCompactSpace B]
    (h : M.SymbolsC3) (R : M.DiamondOrder) (ha : Continuous a) (hp : M.PastEndpoints a m)
    (hb : (h.causal R).BoundedCollar a m) (y : X) :
    ∃ K : Set B, IsCompact K ∧ ∀ x, M.Link x y → a x ∈ K := by
  let K := CompactExhaustion.choice B
  by_contra hn
  have he (n : ℕ) : ∃ x, M.Link x y ∧ a x ∉ K n := by
    by_contra hno
    exact hn ⟨K n,K.isCompact n,fun x hx => by
      by_contra h'
      exact hno ⟨x,hx,h'⟩⟩
  choose v hv hK using he
  exact h.no_escape R ha hp hb y ⟨fun _ => y,v,tendsto_const_nhds,
    Escapes.of_exhaustion K hK,hv⟩

end Vacuum.Global.Ambient
