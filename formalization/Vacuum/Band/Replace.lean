module

public import Vacuum.Band.Germs

/-!
# Identification of an ambient two-jet by agreement on neighborhoods
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Band

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {K : Set X} {A B L σ : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
    {f g : ℝ × X → E} {F G : ι → ℝ × X → E} {u : ℝ × X → V} {U : ι → ℝ × X → V}

theorem TwoJets.congr (h : TwoJets l K A L σ d c F f)
    (he : Germs K f g) (hE : ∀ᶠ i in l, Germs K (F i) (G i)) :
    TwoJets l K A L σ d c G g := by
  refine ⟨h.cut,h.cuts,fun z hz => (h.ref _ hz).congr_of_eventuallyEq (he _ hz).symm,
    ?_,?_,h.gradient.congr ?_ ?_⟩
  · filter_upwards [h.smooth,hE] with i hi hh z hz
    exact (hi _ hz).congr_of_eventuallyEq (hh _ hz).symm
  · exact fun r hr => ((h.values r hr).congr_right (fun z hz =>
      (he z hz.1).eq_of_nhds)).congr (hE.mono fun _ hi z hz => (hi z hz.1).eq_of_nhds)
  · exact fun _ hz => (he _ hz).fderiv
  · exact hE.mono fun _ hi _ hz => (hi _ hz).fderiv

end Vacuum.Band
