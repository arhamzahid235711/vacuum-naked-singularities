module

public import Vacuum.Repair.SkewError

/-!
# Finite-order Cartesian energy on one spacelike slice
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

abbrev State (ι : Type*) := ι → ℝ

abbrev Field (ι : Type*) := ι → Scalar

variable {ι : Type*} [Fintype ι]

def atPoint (U : Field ι) (x : Space) : State ι := fun i => U i x

def words (m : ℕ) := (List.finite_length_le Index m).toFinset

@[simp] lemma mem_words {m : ℕ} {w : Word} : w ∈ words m ↔ w.length ≤ m := by
  simp [words]

def wordEnergy (U : Field ι) (w : Word) := ∑ i, square (jet w (U i))

def energy (m : ℕ) (U : Field ι) := ∑ w ∈ words m, wordEnergy U w

def size (m : ℕ) (U : Field ι) := Real.sqrt (energy m U)

variable {m n : ℕ} {R S C : ℝ} {U V : Field ι}

lemma wordEnergy_nonneg (U : Field ι) (w : Word) : 0 ≤ wordEnergy U w :=
  Finset.sum_nonneg fun _ _ => square_nonneg _

lemma energy_nonneg (m : ℕ) (U : Field ι) : 0 ≤ energy m U :=
  Finset.sum_nonneg fun _ _ => wordEnergy_nonneg _ _

lemma size_nonneg (m : ℕ) (U : Field ι) : 0 ≤ size m U := Real.sqrt_nonneg _

@[simp] lemma size_sq (m : ℕ) (U : Field ι) : size m U ^ 2 = energy m U :=
  Real.sq_sqrt (energy_nonneg m U)

lemma energy_mono (U : Field ι) (hle : n ≤ m) : energy n U ≤ energy m U :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hw => mem_words.mpr ((mem_words.mp hw).trans hle))
    (fun _ _ _ => wordEnergy_nonneg _ _)

lemma size_mono (U : Field ι) (hle : n ≤ m) : size n U ≤ size m U :=
  Real.sqrt_le_sqrt (energy_mono U hle)

lemma square_le_energy (U : Field ι) (w : Word) (hw : w.length ≤ m) (i : ι) :
    square (jet w (U i)) ≤ energy m U :=
  (Finset.single_le_sum (f := fun j => square (jet w (U j))) (fun _ _ => square_nonneg _)
    (Finset.mem_univ i)).trans (Finset.single_le_sum (f := wordEnergy U)
      (fun _ _ => wordEnergy_nonneg _ _) (mem_words.mpr hw))

structure Slice (R : ℝ) (U : Field ι) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (U i)
  outside : ∀ i, Vanishes R (U i)

namespace Slice

omit [Fintype ι] in
section

lemma test (h : Slice R U) (i : ι) : Test (U i) := ⟨h.smooth i,(h.outside i).compact⟩

lemma widen (h : Slice R U) (hl : R ≤ S) : Slice S U :=
  ⟨h.smooth,fun i x hx => h.outside i x (hl.trans_lt hx)⟩

lemma add (h : Slice R U) (k : Slice R V) : Slice R (U+V) :=
  ⟨fun i => (h.smooth i).add (k.smooth i),fun i => (h.outside i).add (k.outside i)⟩

lemma smul (h : Slice R U) (t : ℝ) : Slice R (t • U) :=
  ⟨fun i => ((h.test i).smul t).smooth,fun i => (h.outside i).smul _⟩

end

lemma state_smooth (h : Slice R U) : ContDiff ℝ ∞ (atPoint U) := contDiff_pi.mpr h.smooth

lemma l2 (h : Slice R U) (w : Word) (hw : w.length ≤ m) (i : ι) :
    L2Bound (size m U) (jet w (U i)) :=
  ⟨(h.test i).jets _,size_nonneg _ _, by rw [size_sq]; exact square_le_energy U w hw i⟩

theorem sup (h : Slice R U) (hR : 0 < R)
    (w : Word) (hw : w.length+2 ≤ m) (i : ι) (x : Space) :
    |jet w (U i) x| ≤ embedding R * size m U := by
  apply compact_embedding hR ((h.outside i).jet _) (jet_smooth (h.smooth i) w)
  intro j
  exact h.l2 (j::j::w) (by simpa) i

lemma values (h : Slice R U) (hR : 0 < R) (hm : 2 ≤ m) (x : Space) :
    ‖atPoint U x‖ ≤ embedding R * size m U :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (embedding_nonneg _) (size_nonneg _ _))).mpr
    fun i => h.sup hR [] hm i x

end Slice

end Wave
end Vacuum.Repair
