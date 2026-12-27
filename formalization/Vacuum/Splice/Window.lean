module

public import Vacuum.Flow.Geometric

/-!
# Embedding the crossing interval in the compactified cylinder

P takes global coordinates to local coordinates on the middle band.
The function ψ carries the local radial variable back to global
time. The preimages may meet the ends of the closed band.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Splice
open Band Clock

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {K : Set X} {S T : Set (ℝ × X)} {A B L R σ : ℝ}
    {c : X → ℝ} {d : ι → X → ℝ} {f g : ℝ × X → E}
    {F G : ι → ℝ × X → E} {z : ℝ × X}
    {P : ℝ × X → ℝ × X} {ψ : ℝ → ℝ}

structure Window (K : Set X) (S : Set (ℝ × X)) (L : ℝ)
    (P : ℝ × X → ℝ × X) (ψ : ℝ → ℝ) : Prop where
  compact : IsCompact S
  maps : MapsTo P S (cylinder K)
  reg : ∀ z ∈ S, ContDiffAt ℝ 2 P z
  section_at : ∃ O : Set (ℝ × X), IsOpen O ∧ ∃ Q : ℝ × X → ℝ × X,
    MapsTo P S O ∧ (∀ y ∈ O, DifferentiableAt ℝ Q y ∧ P (Q y) = y) ∧
    ∀ z ∈ S, ∀ᶠ y in 𝓝 z, Q (P y) = y
  labels : ∀ z ∈ S, (P z).2 = z.2
  recovers : ∀ z ∈ S, ψ (P z).1 = z.1
  range : MapsTo ψ (Icc (0:ℝ) 1) (Icc 0 1)
  large : 1 ≤ L
  bound : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, dist (ψ u) (ψ v) ≤ L * dist u v

def Agrees (S : Set (ℝ × X)) (P : ℝ × X → ℝ × X) (f g : ℝ × X → E) :=
  ∀ z ∈ S, f =ᶠ[𝓝 z] g ∘ P

theorem Window.germ (h : Window K S L P ψ) (hz : z ∈ S) (hg : Agrees S P f g) :
    fderiv ℝ f =ᶠ[𝓝 z] fun w => (fderiv ℝ g (P w)).comp (fderiv ℝ P w) := by
  obtain ⟨O,ho,Q,hm,hq,he⟩ := h.section_at
  have hd := h.reg z hz
  filter_upwards [(hg _ hz).fderiv (𝕜 := ℝ),he _ hz,hd.eventually (by simp),
    hd.continuousAt.eventually (ho.eventually_mem (hm hz))] with w hh hw hp hi
  rw [hh]
  by_cases hf : DifferentiableAt ℝ g (P w)
  · exact fderiv_comp w hf (hp.differentiableAt (by norm_num))
  have hn : ¬DifferentiableAt ℝ (g ∘ P) w := by
    intro hg'
    have hx : DifferentiableAt ℝ (g ∘ P) (Q (P w)) := hw.symm ▸ hg'
    apply hf
    apply (hx.comp _ (hq _ hi).1).congr_of_eventuallyEq
    filter_upwards [ho.eventually_mem hi] with y hy
    simp only [Function.comp_apply,(hq y hy).2]
  simp [fderiv_zero_of_not_differentiableAt hf,fderiv_zero_of_not_differentiableAt hn]


theorem Window.twice (h : Window K S L P ψ) (hz : z ∈ S) (hg : Agrees S P f g)
    (hd : DifferentiableAt ℝ (fderiv ℝ g) (P z)) :
    HasFDerivAt (fderiv ℝ f) (chain (jetPair g (P z),jetPair P z)) z := by
  have hu := h.reg _ hz
  have ha := hd.hasFDerivAt.comp z (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hb := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  exact (ha.clm_comp hb).congr_of_eventuallyEq (h.germ hz hg)

theorem Window.separate (h : Window K S L P ψ) (hz : z ∈ S)
    (hc : InRange K c) : dist z.1 (ψ (c z.2)) ≤ L * dist (P z).1 (c (P z).2) := by
  have hd := h.bound _ (h.maps hz).1 _ (hc _ (h.maps hz).2)
  rw [h.recovers _ hz,h.labels _ hz] at hd
  rwa [h.labels _ hz]

theorem Window.away (h : Window K S L P ψ) (hc : InRange K c) (r : ℝ) :
    MapsTo P {z ∈ S | r ≤ dist z.1 (ψ (c z.2))}
      {w ∈ cylinder K | r/L ≤ dist w.1 (c w.2)} := by
  intro z hz
  refine ⟨h.maps hz.1,(div_le_iff₀' (one_pos.trans_le h.large)).mpr ?_⟩
  exact hz.2.trans (h.separate hz.1 hc)

end Vacuum.Splice
