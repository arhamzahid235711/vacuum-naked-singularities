module

public import Vacuum.Geometry.TransportBasis
import Mathlib.Tactic.Positivity

/-! Quantitative rates of two varying fields under tangent lift.
Absolute and difference orders are independent. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Transport

open Set Filter Metric Vacuum.Flow
open scoped Topology ContDiff NNReal
universe u

variable {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {f g : E → E} {p q : X → E} {x : X} {y z : ℝ → X → E}
  {K L : Set X} {S : Set E} {A B t : ℝ}

structure Control (m n : ℕ) (K : Set X) (p q : X → E) (B A : ℝ) : Prop where
  left : ∀ x ∈ K, Size m p x B
  right : ∀ x ∈ K, Size m q x B
  relative : ∀ x ∈ K, Near n p q x A

namespace Control

variable {C : ℝ} {m : ℕ}

theorem seed (h : Control (m+1) (n+1) K p q B A) (hl : L ⊆ K) :
    Control m n L (Flow.seed p) (Flow.seed q) B A :=
  ⟨fun _ hx => (h.left _ (hl hx)).seed,fun _ hx => (h.right _ (hl hx)).seed,
    fun _ hx => seed_near (h.relative _ (hl hx))⟩

theorem mono (h : Control m n K p q B A) (hb : B ≤ C) {U : ℝ} (ha : A ≤ U) :
    Control m n K p q C U :=
  ⟨fun _ hx => (h.left _ hx).mono hb,fun _ hx => (h.right _ hx).mono hb,
    fun _ hx => (h.relative _ hx).mono ha⟩

theorem lifted [FiniteDimensional ℝ E] (m n : ℕ)
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hs : IsCompact S) (R : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {f g : E → E} {A B},
      Control (m+1) (n+1) S f g B A →
      Control m n (S ×ˢ closedBall (0 : X →L[ℝ] E) R)
        (lift X f) (lift X g) (C*B) (D*A) := by
  obtain ⟨C,hC,hc⟩ := lift_price m X hs R
  obtain ⟨D,hD,hd⟩ := lift_price n X hs R
  refine ⟨C,D,hC,hD,?_⟩
  intro f g A B h
  have hh (k : E → E) (hk : ∀ x ∈ S, Size (m+1) k x B) :
      ∀ z ∈ S ×ˢ closedBall (0 : X →L[ℝ] E) R, Size m (lift X k) z (C*B) := by
    intro z hz
    have ht := hc hz (hk _ hz.1).near_zero
    rw [lift_zero] at ht
    exact ht.remove_zero
  exact ⟨hh _ h.left,hh _ h.right,fun _ hz => hd hz (h.relative _ hz.1)⟩

end Control

end Vacuum.Geometry.Transport
