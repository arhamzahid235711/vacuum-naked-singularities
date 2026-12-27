module

public import Vacuum.Global.SpatialCone

/-!
# From synchronous coordinates and a Lipschitz spatial metric to a past trap

The coordinate assumptions are the time covector, the metric itself
and its variation from the initial cone. Causal velocity and all
past-containment conclusions are consequences.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Vacuum.Global.Cone.Strip

variable {X I B E : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Ambient X I} {a : X → B} {p : B} {S : Strip a p E} {G : B → Form E}

/-- Components of the metric in the timelike coordinates.
The vector e is the future unit vector ∂ₜ. The proof below needs
only its timelike sign, the metric and the time covector equation. -/
def Synchronous (S : Strip a p E) (M : Ambient X I) (G : B → Form E) :=
  ∀ u, a u ∈ S.K → ∀ i, u ∈ (M.base i).source →
    ∃ (T : R4 →L[ℝ] ℝ) (Y : R4 →L[ℝ] E) (e : R4),
      HasFDerivAt (S.t ∘ a ∘ (M.base i).symm) T (M.base i u) ∧
      HasFDerivAt (S.x ∘ a ∘ (M.base i).symm) Y (M.base i u) ∧
      (M.data i).timelike (M.base i u) e ∧
      (∀ v, T v = -(M.data i).g (M.base i u) e v) ∧
      ∀ v, (M.data i).g (M.base i u) v v = -(T v)^2 + G (a u) (Y v) (Y v)

structure Spatial (S : Strip a p E) (G : B → Form E) (C : ℝ) : Prop where
  continuous : ContinuousOn G S.K
  positive : ∀ q ∈ S.K, ∀ v, v ≠ 0 → 0 < G q v v
  symmetric : ∀ q ∈ S.K, ∀ v w, G q v w = G q w v
  radius : ∀ q ∈ S.K, S.t q = ‖S.x q‖ → ∀ v, G q (S.x q) v = ⟪S.x q,v⟫
  vertex : ∀ q ∈ S.K, S.t q = 0 → ∀ v, G q v v = ‖v‖^2
  nonneg : 0 ≤ C
  control : ∀ q ∈ S.K, ∃ r ∈ S.K, S.t r = ‖S.x r‖ ∧ S.x r = S.x q ∧
    ‖G r - G q‖ ≤ C*(S.t q-‖S.x q‖)

theorem Synchronous.test (h : S.Synchronous M G) {γ : ℝ → X} {u : ℝ}
    (hγ : M.CausalAt γ u) (hc : a (γ u) ∈ S.K) :
    ∃ d v, HasDerivAt (S.t ∘ a ∘ γ) d u ∧ HasDerivAt (S.x ∘ a ∘ γ) v u ∧
      0 < d ∧ G (a (γ u)) v v ≤ d^2 := by
  obtain ⟨hγ,i,v,hi,_,hv,hcau⟩ := hγ
  obtain ⟨T,Y,e,hT,hY,he,ht,hg⟩ := h (γ u) hc i hi
  have hsig := (M.regular i _ ((M.base i).map_source hi)).signature
  have hx : (M.base i).symm ∘ (M.base i ∘ γ) =ᶠ[𝓝 u] γ := by
    filter_upwards [hγ.preimage_mem_nhds ((M.base i).open_source.mem_nhds hi)] with s hs
    exact (M.base i).left_inv hs
  refine ⟨T v,Y v,(hT.comp_hasDerivAt u hv).congr_of_eventuallyEq ?_,
    (hY.comp_hasDerivAt u hv).congr_of_eventuallyEq ?_,?_,?_⟩
  · exact hx.symm.fun_comp (S.t ∘ a)
  · exact hx.symm.fun_comp (S.x ∘ a)
  · rw [ht,neg_pos]
    have ho := (M.regular i _ ((M.base i).map_source hi)).orient
    exact hcau.elim (hsig.future_pair ho he) (hsig.timelike_pair ho he)
  have hneg : (M.data i).g (M.base i (γ u)) v v ≤ 0 :=
    hcau.elim (fun h => h.1.le) (fun h => h.1.le)
  rw [hg] at hneg
  linarith

variable {C : ℝ}

omit [TopologicalSpace X] in
theorem Spatial.initial (h : S.Spatial G C) {r : B} (hr : r ∈ S.K) (ht : S.t r = ‖S.x r‖)
    (v : E) : speed (S.x r) v ^ 2 ≤ G r v v := by
  refine on_cone (h.symmetric r hr) ?_ (h.radius r hr ht) ?_ v
  · intro w
    by_cases hw : w = 0
    · simp [hw]
    exact (h.positive _ hr _ hw).le
  intro hx
  exact h.vertex r hr (by rw [ht,hx,norm_zero])

theorem Spatial.radial [ProperSpace E] (h : S.Spatial G C) (hM : S.Synchronous M G) :
    ∃ c, 0 ≤ c ∧ S.RadialBound M c := by
  obtain ⟨k,hk,hl⟩ := lower S.compact h.continuous h.positive
  refine ⟨C/k,div_nonneg h.nonneg hk.le,?_⟩
  intro γ u hc hu
  obtain ⟨d,v,ht,hx,hd,hv⟩ := hM.test hc hu
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := h.control _ hu
  have hb := h.initial hr h₁ v
  rw [h₂] at hb
  exact ⟨d,v,ht,hx,hd,Cone.radial hk h.nonneg (sub_nonneg.mpr (S.nonneg _ hu)) hd
    (hl _ hu _) hb h₃ hv⟩

theorem Spatial.box [ProperSpace E] (h : S.Spatial G C) (hM : S.Synchronous M G) :
    Nonempty (M.CollarBox a p) := by
  obtain ⟨c,hc,hv⟩ := h.radial hM
  exact ⟨S.box hc hv⟩

end Vacuum.Global.Cone.Strip
