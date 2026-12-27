module

public import Vacuum.Splice.Join

/-!
# One global power estimate with moving cuts and regular ends

The outer set may be disconnected. Its limiting profile need not
have estimates of the second derivative across an endpoint in a
spacetime extension.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Splice
open Band Clock

universe u
variable {ι : Type*} {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {K : Set X} {S T : Set (ℝ × X)} {A B L R σ : ℝ}
    {c : X → ℝ} {d : ι → X → ℝ} {f g : ℝ × X → E}
    {F G : ι → ℝ × X → E} {z : ℝ × X}
    {P : ℝ × X → ℝ × X} {ψ : ℝ → ℝ}

theorem Window.shift (h : Window K S L P ψ) (hc : InRange K c)
    (hd : ∀ᶠ i in l, InRange K (d i)) (hu : TendstoUniformlyOn d c l K) :
    TendstoUniformlyOn (fun i => ψ ∘ d i) (ψ ∘ c) l K := by
  have hL := one_pos.trans_le h.large
  apply tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [hd,tendstoUniformlyOn_iff.mp hu _ (div_pos he hL)] with i hi hv x hx
  exact (h.bound _ (hc x hx) _ (hi x hx)).trans_lt ((lt_div_iff₀' hL).mp (hv x hx))

theorem Window.stitch [FiniteDimensional ℝ X] [NeBot l]
    (h : Window K S L P ψ) (q : TwoJets l K A B σ d c G g)
    (he : Agrees S P f g) (hE : ∀ᶠ i in l, Agrees S P (F i) (G i))
    (ht : IsCompact T) (hu : cylinder K ⊆ S ∪ T)
    (ha : ∀ᶠ i in l, ∀ z ∈ T, ContDiffAt ℝ 2 (F i) z)
    (hj : Flow.Data l T 2 F f) :
    ∃ C, TwoJets l K C (L*B) σ (fun i => ψ ∘ d i) (ψ ∘ c) F f := by
  obtain ⟨M,N,_,hn,hi,hN⟩ := h.bounds
  obtain ⟨R,hr,hg,hG⟩ := range_bound (isCompact_Icc.prod q.gradient.compact)
    q.gradient.ref.cont q.gradient.uniform
  have h₁ := hj.derivative ht
  have h₂ := h₁.derivative ht
  obtain ⟨D,hD,hk,hK⟩ := h₁.bound ht
  refine ⟨max (R*N+A*L^(1-σ)*M^2) D,fun x hx => h.range (q.cut x hx),
    q.cuts.mono (fun _ hd x hx => h.range (hd x hx)),?_,?_,?_,q.gradient.compact,
    h.joined q.cut he q.gradient.ref hr.le hn hg hi hN ht hu
      h₁.values.1 h₁.diff.1 hD.le hk,?_,?_,h.shift q.cut q.cuts q.gradient.shift,?_,?_⟩
  · intro z hz
    rcases hu hz with hs|hs
    · exact ((q.ref _ (h.maps hs)).comp z
        ((h.reg _ hs).differentiableAt (by norm_num))).congr_of_eventuallyEq (he _ hs)
    exact hj.diff.1 _ hs
  · filter_upwards [ha,hE,q.smooth] with i hi he hg z hz
    rcases hu hz with hs|hs
    · exact ((hg _ (h.maps hs)).comp z
        ((h.reg _ hs).of_le (by norm_num))).congr_of_eventuallyEq (he _ hs)
    exact (hi _ hs).of_le (by norm_num)

  · exact fun _ _ => (join_limits (h.values q he hE) hj.values.2.2 hu).mono fun _ hz => hz.1
  · filter_upwards [hE,q.cuts,q.gradient.app,hG,hK,h₁.values.2.1,h₁.diff.2] with
      i he' hc hg' hj' hk' hd' ht'
    exact h.joined hc he' hg' hr.le hn hj' hi hN ht hu hd' ht' hD.le hk'
  · filter_upwards [ha,hE,q.gradient.smooth] with i hi he hg z hz
    rcases hu hz with hs|hs
    · have hp := h.reg _ hs
      exact (((hg _ (h.maps hs)).comp z (hp.of_le (by norm_num))).clm_comp
        (hp.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq (h.germ hs he)
    exact (hi _ hs).fderiv_right (by norm_num)
  · exact fun _ _ => (join_limits (h.gradient q he hE) h₁.values.2.2 hu).mono fun _ hz => hz.1
  · intro r hr
    refine join_limits (h.hessians q he hE hr) h₂.values.2.2 ?_
    intro z hz
    exact (hu hz.1).imp_left fun hs => ⟨hs,hz.2⟩

end Vacuum.Splice
