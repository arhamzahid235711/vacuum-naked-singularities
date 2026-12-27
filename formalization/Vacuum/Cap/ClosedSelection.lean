module

public import Vacuum.Cap.NestedSelection

/-!
# Compactness up to the exact closed seam, with the regular cap
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

structure Taken (M : ℕ → Lorentz) (E : ℕ → Tetrad) (a : ℝ) (k : ℕ) (V : Set Vec)
    (σ : ℕ → ℕ) (L : Lorentz) : Prop where
  ordinary : Realized (M ∘ σ) (E ∘ σ) k (collared a V) L (frameLimit (E ∘ σ))
  crossing : Crossed (M ∘ σ) (E ∘ σ) (k+2) (zone a (1/5))

theorem select_closed {ι ρ κ : Type*} [Countable ι] [Countable ρ] [Countable κ]
    {M N : ι → ℕ → Lorentz} {E F : ι → ℕ → Tetrad}
    {k n : ι → ℕ} {a d : ι → ℝ} {V : ι → Set Vec}
    {P : ρ → ℕ → Lorentz} {l : ρ → ℕ} {W : ρ → Set Vec}
    {f : κ → ℕ → Vec → ℝ} {Y : κ → Set Vec} {edge : κ → Bool} {m : κ → ℕ}
    (h : ∀ i, Triple (M i) (N i) (E i) (F i) (a i) (1/5) (d i) (n i) (k i))
    (p : ∀ i, PolarCollar (M i) (N i) (E i) (F i) (k i) (V i))
    (hc : ∀ r, Tile (P r) (W r) (l r))
    (ha : ∀ a, Patch (edge a) (m a) (f a) (Y a)) :
    ∃ (σ : ℕ → ℕ) (L R : ι → Lorentz) (Q : ρ → Lorentz)
      (g : κ → List Slot → Vec → ℝ), StrictMono σ ∧
      (∀ i, Taken (M i) (E i) (a i) (k i) (V i) σ (L i) ∧
        Taken (N i) (F i) (a i) (k i) (V i) σ (R i)) ∧
      (∀ r, Developed (P r ∘ σ) (W r) (l r) (Q r)) ∧
      (∀ a, Limits (edge a) (m a) (f a ∘ σ) (Y a) (g a)) := by
  let M₀ (s : ι × Bool) := if s.2 then N s.1 else M s.1
  let E₀ (s : ι × Bool) := if s.2 then F s.1 else E s.1
  have h₁ (s : ι × Bool) :
      FrameAtlas (M₀ s) (E₀ s) (k s.1) (collared (a s.1) (V s.1)) := by
    rcases s with ⟨i,_|_⟩
    · exact (p i).atlas (h i)
    exact (p i).other.atlas (h i).other
  have h₂ (s : ι × Bool) :
      TraceAtlas (M₀ s) (E₀ s) (k s.1+2) (zone (a s.1) (1/5)) := by
    rcases s with ⟨i,_|_⟩
    · exact shell_trace (h i).core.left
    exact shell_trace (h i).core.right
  obtain ⟨σ,L,Q,g,hσ,hL,hh,hQ,hg⟩ := joint_selection h₁ h₂ hc ha
  exact ⟨σ,fun i => L (i,false),fun i => L (i,true),Q,g,hσ,
    fun i => ⟨⟨hL (i,false),hh (i,false)⟩,⟨hL (i,true),hh (i,true)⟩⟩,hQ,hg⟩

variable {M N : ℕ → Lorentz} {E F : ℕ → Tetrad} {L : Lorentz} {σ : ℕ → ℕ}
    {a d : ℝ} {k n : ℕ} {V : Set Vec}

theorem Taken.extension (h : Taken M E a k V σ L) (s : Triple M N E F a (1/5) d n k)
    (p : PolarCollar M N E F k V) (hk : 2 ≤ k) (hσ : StrictMono σ) :
    Extension (M ∘ σ) (E ∘ σ) k (collared a V) L (frameLimit (E ∘ σ)) :=
  ⟨hk,h.ordinary,p.covers (by linarith [s.core.left.lower]),
    fun x hx => hσ.tendsto_atTop.eventually (p.gauge s x hx)⟩

theorem PolarCollar.transition_after (p : PolarCollar M N E F k V)
    (s : Triple M N E F a (1/5) d n k) (hσ : StrictMono σ) :
    Joined (M ∘ σ) (N ∘ σ) (E ∘ σ) (F ∘ σ) :=
  fun x hx hp => (p.join s x hx hp).mono fun _ hy => hσ.tendsto_atTop.eventually hy

theorem Triple.neg_reach (s : Triple M N E F a (1/5) d n k) : Reaches (collared a V) :=
  fun x hx hu => (reaches_negative (a:=a) (b:=1/5)
    (by linarith [s.core.left.lower]) (by norm_num) x hx hu).mono
    fun _ hy hz => .inl (hy hz)

end Vacuum.Cap
