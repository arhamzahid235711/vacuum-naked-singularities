module

public import Vacuum.Instability.Cone
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Spacelike Sobolev regularity

We use local adapted charts, a time interval and an open spatial
domain. All spatial derivatives of each time derivative are weak.
The norm uses one copy per multi-index. The required continuity
is that of each slice norm as in Chruściel, Definition 2.1.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Vacuum.Instability
open Geometry Global

abbrev Space := Fin 3 → ℝ
abbrev Order := Fin 3 → ℕ
def total (α : Order) := ∑ i, α i
def place (t : ℝ) (x : Space) : Vec := Fin.cons t x
def sliceAxis (i : Fin 3) : Space := Pi.single i 1
def bump (i : Fin 3) : Order := Pi.single i 1

abbrev SliceJets := ℕ → Order → ℝ → Space → ℝ

def orders (m : ℕ) : Finset Order :=
  ((Finset.univ : Finset (Fin 3 → Fin (m+1))).image (fun α i => (α i).val)).filter
    (fun α => total α ≤ m)

def sliceSquare (V : Set Space) (u : SliceJets) (k : ℕ) (t : ℝ) :=
  ∑ α ∈ orders (6-k), ∫ x in V, (u k α t x)^2

structure IndexSix (I : Set ℝ) (V : Set Space) (g : Vec → ℝ) (u : SliceJets) : Prop where
  value : ∀ t ∈ I, ∀ x ∈ V, u 0 0 t x = g (place t x)
  slices : ∀ k α, k + total α ≤ 6 → ∀ t ∈ I, MemLp (u k α t) 2 (volume.restrict V)
  time : ∀ k, k ≤ 6 → ContinuousOn (sliceSquare V u k) I
  measurable : ∀ k α, k + total α ≤ 6 →
    AEStronglyMeasurable (fun p : ℝ × Space => u k α p.1 p.2) (volume.restrict (I ×ˢ V))
  spaceDiff : ∀ k α, k + total α < 6 → ∀ i t, t ∈ I →
    ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      (∫ x in V, u k (α + bump i) t x * ψ x) =
        -(∫ x in V, u k α t x * D (sliceAxis i) ψ x)
  timeDiff : ∀ k, k < 6 → ∀ ψ : ℝ × Space → ℝ,
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I ×ˢ V →
      (∫ p in I ×ˢ V, u (k+1) 0 p.1 p.2 * ψ p) =
        -(∫ p in I ×ˢ V, u k 0 p.1 p.2 * D ((1 : ℝ), (0 : Space)) ψ p)

def Interior.indexSix (M : Interior) :=
  ∀ x, ∃ i, x ∈ (M.atlas.base i).source ∧
    ∃ (a b : ℝ) (V : Set Space), IsOpen V ∧
      M.atlas.base i x ∈ (Function.uncurry place '' (Ioo a b ×ˢ V)) ∧
      MapsTo (Function.uncurry place) (Ioo a b ×ˢ V) (M.atlas.base i).target ∧
      (∀ t ∈ Ioo a b, ∀ y ∈ V, ∀ v : Vec, v 0 = 0 → v ≠ 0 →
        0 < (M.atlas.data i).g (place t y) v v) ∧
      ∀ j k, ∃ u, IndexSix (Ioo a b) V
        (fun z => (M.atlas.data i).g z (axis j) (axis k)) u

end Vacuum.Instability
