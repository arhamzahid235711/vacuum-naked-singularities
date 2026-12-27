module

public import Vacuum.Repair.Budgets

/-!
# Uniform bounds on sequences of smooth fields

The constants here can depend on the filling radius. They will be used
only for lower-order terms in the proof of smoothness at fixed radius.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

abbrev Family := ℕ → Scalar

def prolong (w : Word) (F : Family) : Family := fun n => jet w (F n)

def SmoothFamily (F : Family) := ∀ n, ContDiff ℝ ∞ (F n)

def Uniform (m : ℕ) (α a b : ℝ) (F : Family) : Prop :=
  ∃ C : ℝ, ∀ n, Weighted m α b a C (F n)

def Through (m : ℕ) (α a b : ℝ) (r : ℕ) (F : Family) : Prop :=
  ∀ w : Word, w.length ≤ r → Uniform m α a b (prolong w F)

variable {m r : ℕ} {α a b c d : ℝ} {F G : Family}

lemma SmoothFamily.prolonged (h : SmoothFamily F) (w : Word) : SmoothFamily (prolong w F) :=
  fun n => jet_smooth (h n) w

lemma SmoothFamily.mul (hf : SmoothFamily F) (hg : SmoothFamily G) : SmoothFamily (F*G) :=
  fun n => (hf n).mul (hg n)

lemma SmoothFamily.add (hf : SmoothFamily F) (hg : SmoothFamily G) : SmoothFamily (F+G) :=
  fun n => (hf n).add (hg n)

lemma SmoothFamily.neg (hf : SmoothFamily F) : SmoothFamily (-F) :=
  fun n => (hf n).neg

lemma SmoothFamily.smul (hf : SmoothFamily F) (z : ℝ) : SmoothFamily (z • F) :=
  fun n => (contDiff_const (c := z)).mul (hf n)

@[simp] lemma prolong_nil (F : Family) : prolong [] F = F := rfl

lemma prolong_append (w v : Word) (F : Family) :
    prolong (w++v) F = prolong w (prolong v F) :=
  funext fun n => jet_append w v (F n)

lemma prolong_add (hf : SmoothFamily F) (hg : SmoothFamily G) (w : Word) :
    prolong w (F+G) = prolong w F + prolong w G :=
  funext fun n => jet_add_smooth (hf n) (hg n) w

lemma prolong_neg (F : Family) (w : Word) :
    prolong w (-F) = -prolong w F := funext fun n => jet_neg (F n) w

lemma prolong_smul (hf : SmoothFamily F) (w : Word) (z : ℝ) :
    prolong w (z • F) = z • prolong w F :=
  funext fun n => jet_smul (contDiff_infty.mp (hf n) w.length) z w le_rfl

lemma prolong_mul (hf : SmoothFamily F) (hg : SmoothFamily G) (w : Word) (i : Index) :
    prolong (w++[i]) (F*G) =
      prolong w (prolong [i] F * G) + prolong w (F * prolong [i] G) := by
  have he : prolong [i] (F*G) = prolong [i] F * G + F * prolong [i] G :=
    funext fun n => diff_mul ((hf n).differentiable (by simp))
      ((hg n).differentiable (by simp)) i
  rw [prolong_append, he, prolong_add ((hf.prolonged _).mul hg) (hf.mul (hg.prolonged _))]

namespace Uniform

lemma zero (m : ℕ) (α a b : ℝ) : Uniform m α a b 0 :=
  ⟨0,fun _ => Weighted.zero _ _ _ _⟩

lemma add (hf : Uniform m α a b F) (hg : Uniform m α a b G) : Uniform m α a b (F+G) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact ⟨A+B,fun n => (hA n).add (hB n)⟩

lemma neg (hf : Uniform m α a b F) : Uniform m α a b (-F) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨A,fun n => (hA n).neg⟩

lemma smul (hf : Uniform m α a b F) (z : ℝ) : Uniform m α a b (z • F) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨|z| * A,fun n => (hA n).smul z⟩

lemma mul (ha : 0 < a) (hb : 0 ≤ b) (hf : Uniform m α a b F) (hg : Uniform m α a c G) :
    Uniform m α a (b+c) (F*G) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact ⟨productCost m b * A * B,fun n => (hA n).mul ha hb (hB n)⟩

lemma weaken (ha : 0 < a) (hd : 0 ≤ d) (hf : Uniform m α a (d+b) F) :
    Uniform m α a b F := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨A*a^(-d),fun n => (hA n).weaken ha hd⟩

end Uniform

namespace Through

lemma base (hf : Through m α a b r F) : Uniform m α a b F := hf [] (by simp)

lemma lower (hf : Through m α a b r F) {s : ℕ} (hs : s ≤ r) :
    Through m α a b s F := fun w hw => hf w (hw.trans hs)

lemma diff (hf : Through m α a b r F) {s : ℕ} (hs : s < r) (i : Index) :
    Through m α a b s (prolong [i] F) := by
  intro w hw
  rw [← prolong_append]
  exact hf _ (by simp; omega)

lemma product (ha : 0 < a) (hb : 0 ≤ b) (sf : SmoothFamily F) (sg : SmoothFamily G)
    (hf : Through m α a b r F) (hg : Through m α a c r G) :
    Through m α a (b+c) r (F*G) := by
  intro w hw
  induction w using List.reverseRecOn generalizing F G r with
  | nil => exact hf.base.mul ha hb hg.base
  | append_singleton w i ih =>
    rw [prolong_mul sf sg]
    have h : w.length < r := by simpa using hw
    exact (ih (sf.prolonged _) sg (hf.diff h i) (hg.lower h.le) le_rfl).add
      (ih sf (sg.prolonged _) (hf.lower h.le) (hg.diff h i) le_rfl)

end Through
end Vacuum.Repair
