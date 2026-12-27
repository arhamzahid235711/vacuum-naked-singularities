module

public import Vacuum.Repair.Holder
public import Mathlib.Data.Set.Finite.List

/-!
# Uniform weighted inverse theorem, scalar and vector

The constants depend only on m,d,α. The only source restriction beyond
the weighted class is compact support, with no bound on its diameter.
This is the situation in the puncture-repair iteration.
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair

def wordMax (m : ℕ) (F : Word → ℝ) :=
  max 1 (sSup (F '' {w : Word | w.length ≤ m}))

lemma wordMax_ge {m : ℕ} (F : Word → ℝ) (w : Word) (hw : w.length ≤ m) :
    F w ≤ wordMax m F :=
  (le_csSup ((List.finite_length_le Index m).image F).bddAbove
    (mem_image_of_mem F hw)).trans (le_max_right _ _)

lemma wordMax_one (m : ℕ) (F : Word → ℝ) : 1 ≤ wordMax m F := le_max_left _ _

lemma wordMax_pos (m : ℕ) (F : Word → ℝ) : 0 < wordMax m F :=
  one_pos.trans_le (wordMax_one _ _)

namespace Newton

def cost (m : ℕ) (d α : ℝ) :=
  wordMax (m+2) fun w => max (valueFactor m d α w) (holderFactor m d α w)

lemma cost_one (m : ℕ) (d α : ℝ) : 1 ≤ cost m d α := wordMax_one _ _

lemma cost_pos (m : ℕ) (d α : ℝ) : 0 < cost m d α := wordMax_pos _ _

variable {m : ℕ} {d α a K : ℝ} {f : Scalar}

theorem Input.schauder (h : Input m α d a K f) :
    Weighted (m+2) α d a (cost m d α * K) (potential f) := by
  refine ⟨mul_nonneg (cost_pos m d α).le h.data.nonneg, h.regular, ?_, ?_⟩
  · intro w hw x
    have hi : valueFactor m d α w ≤ cost m d α :=
      (le_max_left _ _).trans (wordMax_ge (fun u => max (valueFactor m d α u) (holderFactor m d α u)) w hw)
    apply (h.value w hw x).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi h.data.nonneg)
      (Real.rpow_nonneg (radius_pos h.core _).le _)
  intro w hw x y hxy
  have hi : holderFactor m d α w ≤ cost m d α :=
    (le_max_right _ _).trans (wordMax_ge (fun u => max (valueFactor m d α u) (holderFactor m d α u)) w hw)
  have hr := radius_pos h.core x
  apply (h.holder w hw (show ‖x-y‖ ≤ radius a x / 2 by linarith)).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi h.data.nonneg) (by positivity))
    (Real.rpow_nonneg hr.le _)

theorem inverse (ha : 0 < a) (hd : 0 < d) (hd' : d < 1) (hα : 0 < α) (hα' : α < 1)
    (hf : Weighted m α (d+2) a K f) (hc : HasCompactSupport f) :
    lap (potential f) = f ∧ Weighted (m+2) α d a (cost m d α * K) (potential f) :=
  let h : Input m α d a K f := ⟨ha,hd,hd',hα,hα',hf,hc⟩
  ⟨h.solves,h.schauder⟩

end Newton

namespace Potential

def applies (op : Scalar → Scalar) (U : Potential) : Potential :=
  fun x => (op (fun y => (U y).1) x, fun i => op (fun y => (U y).2 i) x)

def laplace := applies lap
def newton := applies Newton.potential

def Bound (m : ℕ) (α d a K : ℝ) (U : Potential) : Prop :=
  Weighted m α d a K (fun y => (U y).1) ∧
    ∀ i, Weighted m α d a K (fun y => (U y).2 i)

def Compact (U : Potential) : Prop :=
  HasCompactSupport (fun y => (U y).1) ∧
    ∀ i, HasCompactSupport (fun y => (U y).2 i)

variable {m : ℕ} {d α a K : ℝ} {U V : Potential}

theorem inverse (ha : 0 < a) (hd : 0 < d) (hd' : d < 1) (hα : 0 < α) (hα' : α < 1)
    (hf : Bound m α (d+2) a K U) (hc : Compact U) :
    laplace (newton U) = U ∧ Bound (m+2) α d a (Newton.cost m d α * K) (newton U) := by
  have hh := Newton.inverse ha hd hd' hα hα' hf.1 hc.1
  have hX (i : Index) := Newton.inverse ha hd hd' hα hα' (hf.2 i) (hc.2 i)
  refine ⟨?_,hh.2,fun i => (hX i).2⟩
  funext x
  exact Prod.ext (congrFun hh.1 x) (funext fun i => congrFun (hX i).1 x)

theorem newton_sub {K' : ℝ} (hf : Bound m α d a K U) (hc : Compact U)
    (hg : Bound m α d a K' V) (hk : Compact V) :
    newton (U - V) = newton U - newton V := by
  funext x
  exact Prod.ext (congrFun (Newton.potential_sub hf.1.regular.continuous hc.1
    hg.1.regular.continuous hk.1) x) (funext fun i => congrFun
      (Newton.potential_sub (hf.2 i).regular.continuous (hc.2 i)
        (hg.2 i).regular.continuous (hk.2 i)) x)

end Potential
end Vacuum.Repair
