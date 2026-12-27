module

public import Vacuum.Cap.Vacuum

/-!
A single subsequence of actual vacua, their regular central charts, all
ordinary annuli, and the affine crossing patches of UE-004. The scalar
index can include transition functions, frame fields and curvature
observables. The theorem does not assert classical curvature at the
crossing.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

structure Tile (M : ℕ → Lorentz) (U : Set Vec) (k : ℕ) : Prop where
  order : 2 ≤ k
  domain : ∀ᶠ n in atTop, U ⊆ (M n).domain
  vacuum : ∀ᶠ n in atTop, (M n).IsVacuum
  frame : FrameBound M U
  coordinates : ∀ i j, Patch false k (fun n => entry (M n) i j) U

structure Developed (M : ℕ → Lorentz) (U : Set Vec) (k : ℕ) (L : Lorentz) : Prop where
  domain : L.domain = U
  vacuum : L.IsVacuum
  convergence : Classical M L k

/-- Compactness on the countable physical atlas including, in the same
subsequence, the full auxiliary package of ordinary and weighted words. -/
theorem compact {ι κ : Type*} [Countable ι] [Countable κ]
    {M : ι → ℕ → Lorentz} {U : ι → Set Vec} {k : ι → ℕ}
    {f : κ → ℕ → Vec → ℝ} {V : κ → Set Vec} {edge : κ → Bool} {m : κ → ℕ}
    (h : ∀ i, Tile (M i) (U i) (k i))
    (ha : ∀ a, Patch (edge a) (m a) (f a) (V a)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∃ L : ι → Lorentz, ∀ i, Developed (M i ∘ σ) (U i) (k i) (L i)) ∧
      (∃ g : κ → List (Fin 4) → Vec → ℝ,
        ∀ a, Limits (edge a) (m a) (f a ∘ σ) (V a) (g a)) := by
  let I := (ι × Fin 4 × Fin 4) ⊕ κ
  let F : I → ℕ → Vec → ℝ := Sum.elim (fun p n => entry (M p.1 n) p.2.1 p.2.2) f
  let A : I → Set Vec := Sum.elim (fun p => U p.1) V
  let b : I → Bool := Sum.elim (fun _ => false) edge
  let l : I → ℕ := Sum.elim (fun p => k p.1) m
  have hh (p : I) : Patch (b p) (l p) (F p) (A p) := by
    cases p with
    | inl q => exact (h q.1).coordinates _ _
    | inr a => exact ha a
  obtain ⟨σ,hσ,G,hG⟩ := extract hh
  have hL (i : ι) : ∃ L, Developed (M i ∘ σ) (U i) (k i) L := by
    have hi := hσ.tendsto_atTop.eventually (h i).domain
    obtain ⟨L,hU,hc,_⟩ := chart (M := M i ∘ σ)
      (g := fun p q => G (.inl ⟨i,p,q⟩)) (h i).order hi ((h i).frame.subseq hσ)
      (fun p q => hG (.inl ⟨i,p,q⟩))
    exact ⟨L,hU,hc.vacuum (h i).order (hσ.tendsto_atTop.eventually (h i).vacuum),hc⟩
  choose L hl using hL
  exact ⟨σ,hσ,⟨L,hl⟩,fun a => G (.inr a),fun a => hG (.inr a)⟩

end Vacuum.Cap
