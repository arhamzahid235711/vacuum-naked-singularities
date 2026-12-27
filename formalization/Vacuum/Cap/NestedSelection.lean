module

public import Vacuum.Cap.PolarCollar

/-!
# Joint compactness for the central tiles, the annular charts and transition maps

All extra scalar coordinate patches may be included at the first
extraction. The local annular estimates are used at the second one.
The selected central metric charts and all extra limits are retained.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Set Filter Topology

variable {M : ℕ → Lorentz} {E : ℕ → Tetrad} {L : Lorentz} {k : ℕ} {U : Set Vec}
    {σ : ℕ → ℕ} {F : ℕ → Vec → ℝ} {edge : Bool}
    {g : List Slot → Vec → ℝ}

theorem Developed.subseq (h : Developed M U k L) (hσ : StrictMono σ) :
    Developed (M ∘ σ) U k L := by
  have hc := h.convergence
  refine ⟨h.domain,h.vacuum,hσ.tendsto_atTop.eventually hc.inside,hc.regular,?_⟩
  intro i j w hw S hs x hx
  obtain ⟨V,hv,hh⟩ := hc.tends i j w hw S hs x hx
  exact ⟨V,hv,hσ.tendsto_atTop.eventually hh⟩

theorem Limits.subseq (h : Limits edge k F U g) (hσ : StrictMono σ) :
    Limits edge k (F ∘ σ) U g := by
  refine ⟨h.bounds.subseq hσ,?_⟩
  intro w hw S hs x hx
  obtain ⟨V,hv,hh⟩ := h.tends w hw S hs x hx
  exact ⟨V,hv,hσ.tendsto_atTop.eventually hh⟩

theorem Eligible.subseq {x : Vec} (h : Eligible edge k F x) (hσ : StrictMono σ) :
    Eligible edge k (F ∘ σ) x := by
  obtain ⟨V,hv,hp⟩ := h
  exact ⟨V,hv,hp.subseq hσ⟩

theorem FrameAtlas.subseq (h : FrameAtlas M E k U) (hσ : StrictMono σ) :
    FrameAtlas (M ∘ σ) (E ∘ σ) k U :=
  ⟨h.openSet,fun x hx => hσ.tendsto_atTop.eventually (h.fields x hx),
    fun x hx i j => (h.metric x hx i j).subseq hσ,
    fun x hx i j => (h.frame x hx i j).subseq hσ⟩

theorem TraceAtlas.subseq (h : TraceAtlas M E k U) (hσ : StrictMono σ) :
    TraceAtlas (M ∘ σ) (E ∘ σ) k U :=
  fun x hx t j => (h x hx t j).subseq hσ

theorem joint_selection {ι ρ κ : Type*} [Countable ι] [Countable ρ] [Countable κ]
    {M : ι → ℕ → Lorentz} {E : ι → ℕ → Tetrad}
    {k l : ι → ℕ} {U V : ι → Set Vec}
    {N : ρ → ℕ → Lorentz} {n : ρ → ℕ} {W : ρ → Set Vec}
    {f : κ → ℕ → Vec → ℝ} {Y : κ → Set Vec} {edge : κ → Bool} {m : κ → ℕ}
    (h : ∀ i, FrameAtlas (M i) (E i) (k i) (U i))
    (ht : ∀ i, TraceAtlas (M i) (E i) (l i) (V i))
    (hc : ∀ r, Tile (N r) (W r) (n r))
    (ha : ∀ a, Patch (edge a) (m a) (f a) (Y a)) :
    ∃ (σ : ℕ → ℕ) (L : ι → Lorentz) (R : ρ → Lorentz)
      (g : κ → List Slot → Vec → ℝ), StrictMono σ ∧
      (∀ i, Realized (M i ∘ σ) (E i ∘ σ) (k i) (U i) (L i) (frameLimit (E i ∘ σ))) ∧
      (∀ i, Crossed (M i ∘ σ) (E i ∘ σ) (l i) (V i)) ∧
      (∀ r, Developed (N r ∘ σ) (W r) (n r) (R r)) ∧
      (∀ a, Limits (edge a) (m a) (f a ∘ σ) (Y a) (g a)) := by
  obtain ⟨σ,hσ,⟨R,hR⟩,g,hg⟩ := compact hc ha
  obtain ⟨τ,hτ,⟨L,hL⟩,hh,_⟩ := cross_selection (κ:=Empty)
    (fun i => (h i).subseq hσ) (fun i => (ht i).subseq hσ)
    Empty.elim Empty.elim Empty.elim
  exact ⟨σ ∘ τ,L,R,g,hσ.comp hτ,hL,hh,fun r => (hR r).subseq hτ,fun a => (hg a).subseq hτ⟩

end Vacuum.Cap
