module

public import Vacuum.Global.SynchronousJets

/-!
# An actual interior map in common timelike coordinates

At strictly positive proper time the attached map sends interior
points to interior points. The resulting local homeomorphism uses
the same time and spatial labels, including on the central line.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Cone.Marked

variable {X Y B C E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C] [NormedAddCommGroup E]
  [Nonempty X] [Nonempty Y] {a : X → B} {b : Y → C}
  (P : Marked a E) (Q : Marked b E)

def lift : OpenPartialHomeomorph X Y :=
  (P.incl.toOpenPartialHomeomorph a).trans
    ((P.identify Q).trans (Q.incl.toOpenPartialHomeomorph b).symm)

theorem lift_source {x : X} (hx : a x ∈ (P.identify Q).source) : x ∈ (P.lift Q).source := by
  have h₁ : a x ∈ P.chart.target := hx.1
  have h₂ : P.chart.symm (a x) ∈ Q.chart.source := hx.2
  have hi := Q.inside h₂ (show 0 < (P.chart.symm (a x)).1 from
    NNReal.coe_lt_coe.mp (P.strict x h₁))
  refine ⟨mem_univ _,hx,?_⟩
  change P.identify Q (a x) ∈ (Q.incl.toOpenPartialHomeomorph b).target
  rw [Q.incl.toOpenPartialHomeomorph_target]
  exact hi

theorem lifted {x : X} (hx : x ∈ (P.lift Q).source) :
    b (P.lift Q x) = P.identify Q (a x) :=
  (Q.incl.toOpenPartialHomeomorph b).right_inv hx.2.2

theorem labels {x : X} (hx : x ∈ (P.lift Q).source) :
    Q.chart.symm (b (P.lift Q x)) = P.chart.symm (a x) := by
  rw [P.lifted Q hx]
  exact Q.chart.left_inv hx.2.1.2

theorem synchronous {x : X} (hx : x ∈ (P.lift Q).source) :
    Q.tx (b (P.lift Q x)) = P.tx (a x) := by
  simp only [tx,t,Cone.Marked.x,τ,P.labels Q hx]

theorem coordinates {I J : Type*} (M : Ambient X I) (N : Ambient Y J)
    {i : I} {j : J} {x : X} (hx : x ∈ (P.lift Q).source) (hi : x ∈ (M.base i).source)
    (hj : P.lift Q x ∈ (N.base j).source) :
    Q.tx ∘ b ∘ (N.base j).symm ∘ M.chartEmbedding N (P.lift Q) i j =ᶠ[𝓝 (M.base i x)]
      P.tx ∘ a ∘ (M.base i).symm := by
  have ht : Tendsto (M.base i).symm (𝓝 (M.base i x)) (𝓝 x) := by
    simpa only [(M.base i).left_inv hi] using
      ((M.base i).symm.continuousAt ((M.base i).map_source hi)).tendsto
  filter_upwards [ht ((P.lift Q).open_source.mem_nhds hx),
    ((P.lift Q).continuousAt hx |>.tendsto.comp ht) ((N.base j).open_source.mem_nhds hj)]
    with z hs hh
  let y := (M.base i).symm z
  change Q.tx (b ((N.base j).symm (N.base j (P.lift Q y)))) = P.tx (a y)
  rw [(N.base j).left_inv (show P.lift Q y ∈ _ from hh)]
  exact P.synchronous Q hs

end Vacuum.Global.Cone.Marked
