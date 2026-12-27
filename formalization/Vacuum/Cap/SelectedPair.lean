module

public import Vacuum.Cap.FacingContact

/-!
# One subsequence on the paired charts of all controlled shells

The two poles need not use separate markings in the limit. Their
regular chart isometries and their crossing jets are conclusions
of the same selection procedure.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

structure Selected (M : ℕ → Lorentz) (E : ℕ → Tetrad) (a b : ℝ) (k : ℕ)
    (σ : ℕ → ℕ) (L : Lorentz) : Prop where
  ordinary : Realized (M ∘ σ) (E ∘ σ) k (regularBand a b) L (frameLimit (E ∘ σ))
  crossing : Crossed (M ∘ σ) (E ∘ σ) (k+2) (zone a b)

theorem select_pair {ι : Type*} [Countable ι]
    {M N : ι → ℕ → Lorentz} {E F : ι → ℕ → Tetrad}
    {k n : ι → ℕ} {a b d : ι → ℝ}
    (h : ∀ i, Triple (M i) (N i) (E i) (F i) (a i) (b i) (d i) (n i) (k i)) :
    ∃ (σ : ℕ → ℕ) (L R : ι → Lorentz), StrictMono σ ∧ ∀ i,
      Selected (M i) (E i) (a i) (b i) (k i) σ (L i) ∧
      Selected (N i) (F i) (a i) (b i) (k i) σ (R i) := by
  let M₀ (p : ι × Bool) := if p.2 then N p.1 else M p.1
  let N₀ (p : ι × Bool) := if p.2 then M p.1 else N p.1
  let E₀ (p : ι × Bool) := if p.2 then F p.1 else E p.1
  let F₀ (p : ι × Bool) := if p.2 then E p.1 else F p.1
  have ht (p : ι × Bool) : Triple (M₀ p) (N₀ p) (E₀ p) (F₀ p)
      (a p.1) (b p.1) (d p.1) (n p.1) (k p.1) := by
    rcases p with ⟨i,_|_⟩
    · exact h i
    exact (h i).other
  obtain ⟨σ,hσ,⟨L,hL⟩,hc⟩ := dyadic_selection ht
  exact ⟨σ,fun i => L (i,false),fun i => L (i,true),hσ,fun i =>
    ⟨⟨hL (i,false),hc (i,false)⟩,⟨hL (i,true),hc (i,true)⟩⟩⟩

variable {M N : ℕ → Lorentz} {E F : ℕ → Tetrad} {L R : Lorentz} {σ : ℕ → ℕ}
    {a b d : ℝ} {k n : ℕ}

theorem Selected.extension (h : Selected M E a b k σ L) (s : Triple M N E F a b d n k)
    (hk : 2 ≤ k) (hb : 1/5 < b) (hσ : StrictMono σ) :
    Extension (M ∘ σ) (E ∘ σ) k (regularBand a b) L (frameLimit (E ∘ σ)) :=
  ⟨hk,h.ordinary,through_shell (by linarith [s.core.left.lower]) hb,
    fun x hx => hσ.tendsto_atTop.eventually (s.gauge x hx)⟩

theorem Triple.transition_after (s : Triple M N E F a b d n k) (hb : 1/5 < b)
    (hσ : StrictMono σ) :
    Joined (M ∘ σ) (N ∘ σ) (E ∘ σ) (F ∘ σ) :=
  fun x hx hp => (s.joined hb x hx hp).mono fun _ hy => hσ.tendsto_atTop.eventually hy

theorem Selected.coherent (h : Selected M E a b k σ L) (g : Selected N F a b k σ R)
    (s : Triple M N E F a b d n k) (hk : 2 ≤ k) (hb : 1/5 < b) (hσ : StrictMono σ)
    {u v : ℝ} (hv : v ∈ rangeV) (hu : u ∈ Ioc 0 (v/5)) :
    Atlas L R (frameLimit (E ∘ σ)) (frameLimit (F ∘ σ)) 0 u v :=
  (h.extension s hk hb hσ).atlas (g.extension s.other hk hb hσ)
    (s.transition_after hb hσ) hv hu

end Vacuum.Cap
