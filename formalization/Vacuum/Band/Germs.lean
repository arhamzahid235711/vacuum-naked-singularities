module

public import Vacuum.Clock.Front

/-!
# Local identities for fields on both sides of the cut

The derivative is an ambient derivative, even at the boundary of
a compact band. We use equality on neighborhoods when passing
a formula through that derivative.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Band

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {K : Set X} {A B L σ : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
    {f g : ℝ × X → E} {F G : ι → ℝ × X → E} {u : ℝ × X → V} {U : ι → ℝ × X → V}

def Germs (K : Set X) (f g : ℝ × X → E) := ∀ z ∈ cylinder K, f =ᶠ[𝓝 z] g

theorem PowerBound.congr (h : PowerBound K A L σ c f) (he : Germs K f g) :
    PowerBound K A L σ c g := by
  refine ⟨h.convex,h.nonneg,h.lip,h.pos,h.subunit,h.graph,
    h.cont.congr (fun z hz => (he z hz).eq_of_nhds.symm),?_,?_⟩
  · exact fun z hz hn => (h.classical _ hz hn).congr_of_eventuallyEq (he z hz).symm
  · intro z hz hn
    rw [← (he z hz).fderiv_eq]
    exact h.bound _ hz hn

theorem GraphLimit.congr (h : GraphLimit l K A L σ d c F f)
    (he : Germs K f g) (hE : ∀ᶠ i in l, Germs K (F i) (G i)) :
    GraphLimit l K A L σ d c G g := by
  refine ⟨h.compact,h.ref.congr he,(h.app.and hE).mono (fun _ hi => hi.1.congr hi.2),
    ?_,h.shift,?_,?_⟩
  · filter_upwards [h.smooth,hE] with i hu hi z hz
    exact (hu _ hz).congr_of_eventuallyEq (hi z hz).symm
  · exact fun r hr => ((h.off r hr).congr_right (fun z hz =>
      (he z hz.1).eq_of_nhds)).congr (hE.mono fun _ hi z hz => (hi z hz.1).eq_of_nhds)
  · exact fun r hr => ((h.derivative r hr).congr_right (fun z hz =>
      (he z hz.1).fderiv_eq)).congr (hE.mono fun _ hi z hz => (hi z hz.1).fderiv_eq)

end Vacuum.Band
