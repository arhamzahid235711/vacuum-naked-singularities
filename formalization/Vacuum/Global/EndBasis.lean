module

public section

/-!
The countable basis part of the RSR end criterion, Theorem MS, p. 5.
This step permits a different bad generator on every escaping cut.
-/

universe u v w
namespace Vacuum.Global

/-- For nested tails of a countable basis at an end, the uniform test over all
points of all sufficiently late cuts is equivalent to absence of a sequence
escaping the end with a single common failed threshold. -/
theorem end_basis_iff {Cut : Type u} {Dir : Type v} {Threshold : Type w}
    (late : Nat → Cut → Prop) (exceeds : Threshold → Cut → Dir → Prop)
    (nested : ∀ {m n : Nat}, m ≤ n → ∀ c, late n c → late m c) :
    (∀ A, ∃ n, ∀ c, late n c → ∀ ξ, exceeds A c ξ) ↔
      ¬ ∃ A, ∃ c : Nat → Cut, ∃ ξ : Nat → Dir,
        (∀ m, ∃ k, ∀ n, k ≤ n → late m (c n)) ∧
        (∀ n, ¬ exceeds A (c n) (ξ n)) := by
  constructor
  · intro hu hs
    obtain ⟨a, c, ξ, hc, hf⟩ := hs
    obtain ⟨m, hm⟩ := hu a
    obtain ⟨k, hk⟩ := hc m
    exact hf k (hm (c k) (hk k (Nat.le_refl k)) (ξ k))
  · intro h A
    apply Classical.byContradiction
    intro hn
    have hp : ∀ n, ∃ p : Cut × Dir, late n p.1 ∧ ¬ exceeds A p.1 p.2 := by
      intro n
      obtain ⟨c, hc⟩ := Classical.not_forall.mp (fun hh => hn ⟨n, hh⟩)
      obtain ⟨hl, hξ⟩ := Classical.not_imp.mp hc
      obtain ⟨ξ, hξ⟩ := Classical.not_forall.mp hξ
      exact ⟨(c, ξ), hl, hξ⟩
    obtain ⟨p, hgood⟩ := Classical.axiomOfChoice hp
    exact h ⟨A, fun n => (p n).1, fun n => (p n).2,
      fun m => ⟨m, fun n hmn => nested hmn _ (hgood n).1⟩, fun n => (hgood n).2⟩

end Vacuum.Global
