module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.Linarith
public import Vacuum.Global.EndBasis

/-!
# The marked end test
The input is the maximal inward physical affine length for each positive
marked cut and each generator. The test quantifies over all sufficiently
late cuts, uniformly over their points. Values at nonpositive cuts have
no significance. No field equation is needed for this part.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Vacuum.Global

/-- The second argument labels the point on an affine cut. The first is the
cut's affine parameter in the chosen vertex normalization. -/
abbrev EndLength (Dir : Type*) := ℝ → Dir → ℝ≥0∞

variable {Dir : Type*}

/-- For every finite threshold, every point of every sufficiently late cut
has a longer inward normal geodesic. This is (End) in Theorem MS. -/
def CompleteEnd (L : EndLength Dir) : Prop :=
  ∀ A : ℝ, ∃ r : ℝ, 0 < r ∧ ∀ s ≥ r, ∀ ξ, ENNReal.ofReal A < L s ξ

/-- A sequence of escaping marked cuts with a common upper bound on one
inward length per cut. The directions may vary with the index. -/
def IncompleteEnd (L : EndLength Dir) : Prop :=
  ∃ C : ℝ, ∃ r : ℕ → ℝ, ∃ ξ : ℕ → Dir, Tendsto r atTop atTop ∧
    ∀ n, 0 < r n ∧ L (r n) (ξ n) ≤ ENNReal.ofReal C

/-- Stronger pointwise conclusion for the smooth side of MS-5g. -/
def AllNormalsInfinite (L : EndLength Dir) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ ξ, L s ξ = ∞

theorem AllNormalsInfinite.complete {L : EndLength Dir} (h : AllNormalsInfinite L) :
    CompleteEnd L := by
  intro A
  refine ⟨1, one_pos, fun s hs ξ => ?_⟩
  rw [h s (zero_lt_one.trans_le hs) ξ]
  exact ENNReal.ofReal_lt_top

theorem CompleteEnd.not_incomplete {L : EndLength Dir} (h : CompleteEnd L) :
    ¬ IncompleteEnd L := by
  rintro ⟨C, r, ξ, hr, hξ⟩
  obtain ⟨s, _, hs⟩ := h C
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp hr s).exists
  exact (hs (r n) hn (ξ n)).not_ge (hξ n).2

/-- Countable-basis extraction on the strictly positive half-line, with no
continuity or measurability assumption on the family of maximal lengths. -/
theorem completeEnd_iff_not_incompleteEnd (L : EndLength Dir) :
    CompleteEnd L ↔ ¬ IncompleteEnd L := by
  refine ⟨fun h => h.not_incomplete, fun no => ?_⟩
  let late (n : ℕ) (s : {s : ℝ // 0 < s}) := (n : ℝ) ≤ s.val
  have hn : ∀ {m n : ℕ}, m ≤ n → ∀ s, late n s → late m s :=
    fun h _ hs => (Nat.cast_le.mpr h).trans hs
  have hu := end_basis_iff late (fun (A : ℝ) s ξ => ENNReal.ofReal A < L s.val ξ) hn
  have hp : ∀ A : ℝ, ∃ n, ∀ s, late n s → ∀ ξ, ENNReal.ofReal A < L s.val ξ := by
    apply hu.mpr
    rintro ⟨A, c, ξ, he, hf⟩
    apply no
    refine ⟨A, fun n => (c n).val, ξ, tendsto_atTop.mpr ?_,
      fun n => ⟨(c n).property, le_of_not_gt (hf n)⟩⟩
    intro b
    obtain ⟨m, hm⟩ := exists_nat_gt b
    obtain ⟨k, hk⟩ := he m
    exact eventually_atTop.mpr ⟨k, fun n hn => hm.le.trans (hk n hn)⟩
  intro A
  obtain ⟨n, h⟩ := hp A
  refine ⟨max (n : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun s hs ξ => ?_⟩
  have hpos := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hs)
  exact h ⟨s,hpos⟩ ((le_max_left _ _).trans hs) ξ

theorem incompleteEnd_iff_not_completeEnd (L : EndLength Dir) :
    IncompleteEnd L ↔ ¬ CompleteEnd L := by
  rw [completeEnd_iff_not_incompleteEnd, not_not]

/-- A bounded choice of normals beyond one positive affine cut suffices.
The upper bound is chosen before any escaping sequence. -/
theorem incompleteEnd_of_uniform_choice {L : EndLength Dir} {C s₀ : ℝ}
    (h : ∀ s ≥ s₀, ∃ ξ, L s ξ ≤ ENNReal.ofReal C) :
    IncompleteEnd L := by
  apply (incompleteEnd_iff_not_completeEnd L).mpr
  intro he
  obtain ⟨s, _, hs⟩ := he C
  obtain ⟨ξ, hξ⟩ := h (max s s₀) (le_max_right _ _)
  exact (hs _ (le_max_left _ _) ξ).not_ge hξ

/-- MS-R1. The special normal may be taken at any maximum of the cut clock.
The hypotheses on its length are only needed at such a maximum. -/
theorem incompleteEnd_of_clock_maximum [TopologicalSpace Dir] [CompactSpace Dir]
    [Nonempty Dir] {L : EndLength Dir} (clock : ℝ → Dir → ℝ) {s₀ C : ℝ}
    (hc : ∀ s ≥ s₀, Continuous (clock s))
    (hL : ∀ s ≥ s₀, ∀ ξ, (∀ η, clock s η ≤ clock s ξ) →
      L s ξ ≤ ENNReal.ofReal C) :
    IncompleteEnd L := by
  apply incompleteEnd_of_uniform_choice (C := C) (s₀ := s₀)
  intro s hs
  obtain ⟨ξ, _, hξ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hc s hs).continuousOn
  exact ⟨ξ, hL s hs ξ fun _ => hξ (Set.mem_univ _)⟩

end Vacuum.Global
