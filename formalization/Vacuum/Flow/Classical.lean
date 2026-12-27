module

public import Vacuum.Flow.Kinetic

/-!
# Classical convergence on an interior compact set

The neighbourhood required for the total derivative is essential at
the end cuts of the affine chart. Work on a larger compact set and
then restrict the smoothness assertions to its interior.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}

variable {K L : Set X} {S : Set E} {f : ℝ → E → E} {F : ι → ℝ → E → E}
  {p : X → E} {P : ι → X → E} {y : ℝ → X → E} {Z : ι → ℝ → X → E}
namespace Data

theorem derivative [FiniteDimensional ℝ X] (h : Data l K (n+1) P p) (hk : IsCompact K) :
    Data l K n (fun i => fderiv ℝ (P i)) (fderiv ℝ p) :=
  h.next.post hk (φ := Prod.snd) contDiff_snd

theorem classical [FiniteDimensional ℝ X] (h : Data l K n P p) (hk : IsCompact K) :
    (∀ x ∈ interior K, ContDiffAt ℝ n p x) ∧
      ∀ᶠ i in l, ∀ x ∈ interior K, ContDiffAt ℝ n (P i) x := by
  induction n generalizing E with
  | zero =>
    obtain ⟨hc,ha,_⟩ := h.values
    simp only [Nat.cast_zero,contDiffAt_zero]
    exact ⟨fun _ hx => ⟨K,mem_interior_iff_mem_nhds.mp hx,hc⟩,
      ha.mono fun _ hi _ hx => ⟨K,mem_interior_iff_mem_nhds.mp hx,hi⟩⟩
  | succ n ih =>
    obtain ⟨hc,ha⟩ := ih (h.derivative hk)
    obtain ⟨hd,hb⟩ := h.diff
    simp only [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun _ hx => ⟨fderiv ℝ p,⟨K,mem_interior_iff_mem_nhds.mp hx,
      fun _ hz => (hd _ hz).hasFDerivAt⟩,hc _ hx⟩,?_⟩
    filter_upwards [ha,hb] with i hi hi' x hx
    exact ⟨fderiv ℝ (P i),⟨K,mem_interior_iff_mem_nhds.mp hx,
      fun _ hz => (hi' _ hz).hasFDerivAt⟩,hi _ hx⟩

theorem positive {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    {q : X → ℝ} {Q : ι → X → ℝ} (h : Data l K 0 Q q)
    (hk : IsCompact K) (hp : ∀ x ∈ K, 0 < q x) :
    ∃ m > 0, (∀ x ∈ K, m ≤ q x) ∧ ∀ᶠ i in l, ∀ x ∈ K, m ≤ Q i x := by
  by_cases he : K.Nonempty
  · obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn he h.values.1
    have hq := hp z hz
    refine ⟨q z / 2,half_pos hq,fun _ hx => (half_le_self hq.le).trans (hm hx),?_⟩
    filter_upwards [tendstoUniformlyOn_iff.mp h.values.2.2 _ (half_pos hq)] with i hi x hx
    have hd := hi x hx
    rw [Real.dist_eq,abs_lt] at hd
    have hm' : q z ≤ q x := hm hx
    linarith
  · exact ⟨1,one_pos,fun _ hx => (he ⟨_,hx⟩).elim,Eventually.of_forall
      fun _ _ hx => (he ⟨_,hx⟩).elim⟩

theorem restrict {L : Set Y} {g : Y → X}
    (h : Data l K n P p) (hg : ContinuousOn g L) (hm : MapsTo g L K) :
    Data l L 0 (fun i => P i ∘ g) (p ∘ g) :=
  Data.of_continuous (h.values.1.comp hg hm)
    (h.values.2.1.mono fun _ hi => hi.comp hg hm) ((h.values.2.2.comp g).mono hm)

end Data
end Vacuum.Flow
