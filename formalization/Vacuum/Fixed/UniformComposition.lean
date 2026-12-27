module

public import Vacuum.Fixed.LaplacianChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pullback uniformly on smooth test profiles

The constant is allowed to depend on the actual change of
height. It multiplies the norm of the test at the very same
order. No higher test norm occurs in this bound.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change

def Pull {k : ℕ} (a : Axis k) (n : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → ℝ} {A : ℝ}, Test f → Estimate n f A →
    Estimate n (along k f a) (C*A)

variable {m n k : ℕ} {a : Axis k} {p w : Fields k} {b : ℝ → ℝ}

theorem Symbol.step (h : Symbol m a p w b) (hk : 15 ≤ k) (h₀ : 7 ≤ m)
    (h₁ : m ≤ k) (hn : n ≤ m) (hp : Pull a n) : Pull a (n+2) := by
  obtain ⟨C,hc,hpull⟩ := hp
  obtain ⟨B,hb⟩ := h.mem
  obtain ⟨E,he⟩ := h.remainder_mem (by omega) h₁
  have hb' := hb.nonneg
  have he' := he.nonneg
  have hs := productBound_nonneg n zero_le_one
  refine ⟨C+productBound n 1*(C*B)+productBound n 1*(C*4*E),by positivity,?_⟩
  intro f A hf ha
  have hx := hpull hf (ha.lower_order (by omega))
  have hu := scalar_product (hpull hf.lap ((smooth_laplace hf.smooth).2.lower ha))
    ((hf.lap.along_mem hk a).lower (by omega)) hb h₀ hn
  have hv := scalar_product (hpull hf.derivative (hf.D_bound ha))
    ((hf.derivative.along_mem hk a).lower (by omega)) he h₀ hn
  apply (h.separated hf).lift (hf.along_even _ _)
  exact (hx.sub (hu.add hv)).mono (by apply le_of_eq; ring)

theorem Symbol.pull (h : Symbol m a p w b) (hk : 15 ≤ k) (h₀ : 7 ≤ m)
    (h₁ : m ≤ k) (hn : n ≤ m+2) : Pull a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨6,by norm_num,fun hf he => h.zero hf he⟩
    | succ n =>
      cases n with
      | zero => exact ⟨6,by norm_num,fun hf he => h.one hf he⟩
      | succ n => exact h.step hk h₀ h₁ (by omega) (ih n (by omega) (by omega))

theorem Axis.pull (a : Axis k) (hk : 15 ≤ k) (hs : Tiny (k-2) a.d) (h₁ : a.F 1 = 1) :
    Pull a k := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  obtain ⟨_,_,_,h⟩ := a.symbol (by omega) hs h₁
  exact h.pull hk (by omega) (by omega) le_rfl

end Vacuum.Fixed.Zonal.Change
