module

public import Vacuum.Global.PastFan

/-!
# A continuation chart across the support disk

Both geodesics have regular endpoints in their respective charts.
For each sufficiently late anchor only a single linear map between
the two tangent spaces is used. The construction never requires a
bound for this map uniform in the anchor time.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open CoordinateData

namespace CoordinateData.Fan
variable {D : CoordinateData} {β : ℝ → Phase} {U : Set R4}

structure Target (G : D.Fan (β 0).1) (U : Set R4) (s : ℝ) : Prop where
  endpoint : G.exp (approach β s) = (β 0).1
  smooth : ContDiffAt ℝ 3 G.exp (approach β s)
  near : ∀ᶠ w in 𝓝 (approach β s), D.Radial G.flow w ∧
    ∀ t ∈ Icc (0:ℝ) 1, (G.flow (t,w)).1 ∈ U

theorem target (G : D.Fan (β 0).1)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt β (D.spray (β t)) t)
    (hu : U ∈ 𝓝 (β 0).1) :
    ∀ᶠ s in 𝓝 (0:ℝ), Target (β := β) G U s := by
  have ht := approach_limit hd.self_of_nhds.continuousAt
  filter_upwards [G.track hd,ht.eventually (G.exp_regular.eventually (by norm_num)),
    ht.eventually ((G.near.and (G.chart_tube hu)).eventually_nhds)] with s hh hs hn
  refine ⟨?_,hs,hn⟩
  rw [exp,hh.2.2 1 (by simp)]
  simp

end CoordinateData.Fan

namespace Ambient
variable {X Y I J P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  {M : Ambient X I} {A : PhysicalAtlas Y P J} {i : I} {j : J}
  {α β : ℝ → Phase} {s : ℝ} {L : R4 → ℝ} {V : Set X} {f : X → Y}

def repr (M : Ambient X I) (i : I) (V : Set X) : Set R4 :=
  {x | x ∈ (M.base i).target ∧ (M.base i).symm x ∈ V}

structure MatchedAnchor (M : Ambient X I) (i : I) (A : PhysicalAtlas Y P J) (j : J)
    (f : X → Y) (α β : ℝ → Phase) (s : ℝ) : Prop where
  inside : f ((M.base i).symm (approach α s).1) ∈ (A.base j).source
  matchPhase : approach β s = (A.base j (f ((M.base i).symm (approach α s).1)),
    fderiv ℝ (A.base j ∘ f ∘ (M.base i).symm) (approach α s).1 (approach α s).2)

theorem LocalMapOn.bridge [T2Space P] (h : M.LocalMapOn A.ambient f V) (ho : IsOpen V)
    {G : (M.data i).Fan (α 0).1} {K : (A.data j).Fan (β 0).1}
    (hs : Fan.Past (α := α) G L (M.repr i V) s)
    (ht : Fan.Target (β := β) K (A.base j).target s)
    (ha : MatchedAnchor M i A j f α β s) :
    ∃ H : R4 → R4, ContDiffAt ℝ 3 H (α 0).1 ∧ H (α 0).1 = (β 0).1 ∧
      ∀ᶠ x in 𝓝 (α 0).1, L (α 0).1 < L x →
        A.base j (f ((M.base i).symm x)) = H x ∧ f ((M.base i).symm x) ∈ (A.base j).source := by
  let b := (α (-s)).1
  let Λ := fderiv ℝ (A.base j ∘ f ∘ (M.base i).symm) b
  let y (x : R4) : Phase := (b,G.log (b,x))
  let w (x : R4) : Phase := (A.base j (f ((M.base i).symm b)),Λ (G.log (b,x)))
  have hw : w (α 0).1 = approach β s := by
    change (A.base j (f ((M.base i).symm b)),
      Λ (G.log ((α (-s)).1,(α 0).1))) = _
    rw [hs.anchored]
    exact ha.matchPhase.symm
  have hReg : ContDiffAt ℝ 3 w (α 0).1 :=
    contDiffAt_const.prodMk (Λ.contDiff.contDiffAt.comp _
      (hs.smooth.comp (f := fun x => (b,x)) (α 0).1 (contDiffAt_const.prodMk contDiffAt_id)))
  have hw' : Tendsto w (𝓝 (α 0).1) (𝓝 (approach β s)) := hw ▸ hReg.continuousAt.tendsto
  have hk : ContDiffAt ℝ 3 K.exp (w (α 0).1) := by rw [hw]; exact ht.smooth
  refine ⟨K.exp ∘ w,hk.comp _ hReg,by rw [Function.comp_apply,hw,ht.endpoint],?_⟩
  filter_upwards [hs.near,hw'.eventually ht.near] with x hx hv hL
  have hz := h.transfer (i := i) (j := j) (F := G.flow) (G := K.flow) (z := y x) (w := w x)
    ho hx.1 hv.1 (hx.2.2 hL) hv.2 ha.inside rfl
  have he : (G.flow (1,y x)).1 = x := hx.2.1
  rw [he] at hz
  exact hz

end Ambient
end Vacuum.Global
