module

public import Vacuum.Repair.TangentEquation

/-!
# Trading one spatial derivative for a larger symmetric system
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

def piece (w : Word) (F : Spacetime) (z : Event) := jet w (atTime F z.1) z.2

def Level {ι : Type*} (m : ℕ) (a : ℝ) (U : Column ι) (z : Event) : Prop :=
  ∀ i (w : Word), w.length ≤ m → |piece w (U i) z| ≤ a

def Gap {ι : Type*} (m : ℕ) (a : ℝ) (U V : Column ι) (z : Event) : Prop :=
  ∀ i (w : Word), w.length ≤ m → |piece w (U i) z - piece w (V i) z| ≤ a

variable {ι : Type*} [Fintype ι] {r T R a b : ℝ} {p : Space} {z : Event} {m n : ℕ}
    {U V : Column ι} {F : Spacetime} {L : Law ι r}

lemma piece_append (w : Word) (k : Index) (F : Spacetime) :
    piece (w++[k]) F = piece w (sd k F) := by
  funext y
  rw [piece,jet_append]
  rfl

lemma piece_cons (w : Word) (k : Index) (F : Spacetime) :
    piece (k::w) F = sd k (piece w F) := rfl

lemma smooth_piece (h : SmoothAt F z) (w : Word) : SmoothAt (piece w F) z := by
  induction w with
  | nil => exact h
  | cons k w ih => exact smooth_sd ih k

omit [Fintype ι] in
lemma Level.mono (h : Level m a U z) (hn : n ≤ m) (ha : a ≤ b) : Level n b U z :=
  fun i w hw => (h i w (hw.trans hn)).trans ha

omit [Fintype ι] in
lemma Gap.mono (h : Gap m a U V z) (hn : n ≤ m) (ha : a ≤ b) : Gap n b U V z :=
  fun i w hw => (h i w (hw.trans hn)).trans ha

lemma Level.state (h : Level m a U z) (ha : 0 ≤ a) : ‖evaluate U z‖ ≤ a :=
  (pi_norm_le_iff_of_nonneg ha).mpr fun i => h i [] (Nat.zero_le _)

lemma Gap.state (h : Gap m a U V z) (ha : 0 ≤ a) : ‖evaluate U z - evaluate V z‖ ≤ a :=
  (pi_norm_le_iff_of_nonneg ha).mpr fun i => h i [] (Nat.zero_le _)

omit [Fintype ι] in
lemma Level.step (h : Level (m+1) a U z) : Level m a (enrich U) z := by
  rintro ⟨_|k,i⟩ w hw
  · exact h i w (by omega)
  have he := h i (w++[k]) (by simpa)
  rw [piece_append] at he
  exact he

omit [Fintype ι] in
lemma Gap.step (h : Gap (m+1) a U V z) : Gap m a (enrich U) (enrich V) z := by
  rintro ⟨_|k,i⟩ w hw
  · exact h i w (by omega)
  have he := h i (w++[k]) (by simpa)
  rw [piece_append,piece_append] at he
  exact he

lemma Solves.step (h : Solves L T p R U) (hb : ∀ z ∈ cyl T p R, Level (m+1) r U z) :
    Solves L.tangent T p R (enrich U) :=
  h.tangent fun z hz => (hb z hz).step.state L.radius.le

lemma Solves.flat (L : Law ι r) (T : ℝ) (p : Space) (R : ℝ) :
    Solves L T p R (0 : Column ι) := by
  refine ⟨fun _ _ _ => contDiffAt_const,fun z _ => ?_,fun z _ i => ?_⟩
  · change ‖(0:State ι)‖ ≤ r
    rw [norm_zero]
    exact L.radius.le
  have hz : evaluate (0 : Column ι) z = 0 := rfl
  simp [hz,td,act,sd,diff,L.zero,show atTime 0 z.1 = 0 from rfl]


end Wave
end Vacuum.Repair
