module

public import Vacuum.Fixed.UniformComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing the sharp-order estimate to arbitrary profiles

The finite sums are smooth and have the same norm upper bound.
The limiting assertion uses only finitely many moment tests at
a time and uniform convergence on the closed interval.
-/

@[expose] public section
noncomputable section
open Set Filter
namespace Vacuum.Fixed.Zonal.Change

structure Height (F : ℝ → ℝ) : Prop where
  cont : ContinuousOn F heights
  maps : MapsTo F heights heights
  odd : Reflects (-1) F

def Controls (n : ℕ) (F : ℝ → ℝ) (C : ℝ) :=
  ∀ {f : ℝ → ℝ} {A : ℝ}, Test f → Estimate n f A → Estimate n (f ∘ F) (C*A)

structure Acts (k : ℕ) (F : ℝ → ℝ) : Prop extends Height F where
  control : ∃ C, 0 ≤ C ∧ Controls k F C

variable {m n k : ℕ} {a : Axis k} {F f : ℝ → ℝ} {A C : ℝ}

theorem Axis.height (a : Axis k) : Height a.F := ⟨a.cont,a.maps,a.odd⟩

theorem Height.even (h : Height F) (hi : Invariant f) : Invariant (f ∘ F) := by
  intro t ht
  rw [Function.comp_apply,Function.comp_apply,h.odd _ ht,neg_one_mul]
  exact hi _ (abs_le.mpr (h.maps (abs_le.mp ht)))

theorem Controls.extend (h : Controls n F C) (hu : Height F) (hc : 0 ≤ C)
    (hf : InOrder 3 f) (he : Estimate n f A) : Estimate n (f ∘ F) (C*A) := by
  obtain ⟨_,hz⟩ := hf
  have hs (s) := h (smooth_modes f s) (mode_estimate he s)
  have ht := ((mode_approx le_rfl hz).limit.comp F).mono (show heights ⊆ F ⁻¹' heights from hu.maps)
  apply Estimate.of_limit (he.cont.comp hu.cont hu.maps) (hu.even he.invariant)
    (mul_nonneg hc he.nonneg) (Eventually.of_forall fun s => (hs s).cont) ht
  exact Eventually.of_forall fun s => (hs s).partial_bound

theorem Axis.acts (a : Axis k) (hk : 15 ≤ k) (ht : Tiny (k-2) a.d) (h₁ : a.F 1 = 1) :
    Acts k a.F := ⟨a.height,a.pull hk ht h₁⟩

theorem Acts.estimate (h : Acts k F) (hk : 3 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∀ {f : ℝ → ℝ} {A : ℝ}, Estimate k f A → Estimate k (f ∘ F) (C*A) := by
  obtain ⟨C,hc,hs⟩ := h.control
  exact ⟨C,hc,fun he => hs.extend h.toHeight hc ⟨_,he.lower_order hk⟩ he⟩

theorem composition (hk : 15 ≤ k) : ∃ r, 0 < r ∧ ∀ a : Axis k, a.d ≤ r → a.F 1 = 1 →
    ∃ C, 0 ≤ C ∧ ∀ {f : ℝ → ℝ} {A : ℝ}, Estimate k f A → Estimate k (f ∘ a.F) (C*A) := by
  obtain ⟨r,hr,ht⟩ := tiny_radius (k-2)
  exact ⟨r,hr,fun a ha h₁ => (a.acts hk (ht _ ha) h₁).estimate (by omega)⟩

end Vacuum.Fixed.Zonal.Change
