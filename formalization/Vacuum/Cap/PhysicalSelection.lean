module

public import Vacuum.Cap.LocalMetric

/-! One subsequence for the regular centre, all angular shells,
the crossing fields and any further countable family of labels. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Set Filter Topology

structure FrameAtlas (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ) (U : Set Vec) : Prop where
  openSet : IsOpen U
  fields : ∀ x ∈ U, ∀ᶠ j in atTop, NullAt (M j) (E j) x ∧ (M j).IsVacuum
  metric : ∀ x ∈ U, ∀ i l, Eligible false (k+2) (fun j => entry (M j) i l) x
  frame : ∀ x ∈ U, ∀ i l, Eligible false (k+1) (fun j z => E j i z l) x

theorem simultaneous {ι κ : Type*} [Countable ι] [Countable κ]
    {M : ι → ℕ → Lorentz} {E : ι → ℕ → Tetrad} {k : ι → ℕ} {U : ι → Set Vec}
    (h : ∀ i, FrameAtlas (M i) (E i) (k i) (U i))
    (edge : κ → Bool) (m : κ → ℕ) (F : κ → ℕ → Vec → ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∃ L : ι → Lorentz, ∀ i, Realized (M i ∘ σ) (E i ∘ σ) (k i) (U i)
        (L i) (frameLimit (E i ∘ σ))) ∧
      ∀ i x, Eligible (edge i) (m i) (F i) x → Settled (edge i) (m i) (F i ∘ σ) x := by
  let I := ι × Slot × Slot
  let H : I ⊕ I ⊕ κ → ℕ → Vec → ℝ :=
    Sum.elim (fun p j => entry (M p.1 j) p.2.1 p.2.2)
      (Sum.elim (fun p j z => E p.1 j p.2.1 z p.2.2) F)
  let b : I ⊕ I ⊕ κ → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) edge)
  let d : I ⊕ I ⊕ κ → ℕ :=
    Sum.elim (fun p => k p.1 + 2) (Sum.elim (fun p => k p.1 + 1) m)
  obtain ⟨σ,hσ,hq⟩ := pick b d H
  have hF (i : ι) : Framed (M i ∘ σ) (E i ∘ σ) (k i) (U i) :=
    ⟨(h i).openSet,fun x hx => hσ.tendsto_atTop.eventually ((h i).fields x hx),
      fun x hx p t => hq (.inl ⟨i,p,t⟩) _ ((h i).metric x hx p t),
      fun x hx p t => hq (.inr (.inl ⟨i,p,t⟩)) _ ((h i).frame x hx p t)⟩
  choose L _ hL using fun i => (hF i).realize
  exact ⟨σ,hσ,⟨L,hL⟩,fun i => hq (.inr (.inr i))⟩

end Vacuum.Cap
