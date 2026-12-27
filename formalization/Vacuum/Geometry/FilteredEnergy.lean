module

public import Vacuum.Geometry.FilteredBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The concrete weighted forms used in (7) and the row error ledger.
One constant per finite word works on every compact stereographic
patch, uniformly in the fields.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Complex Set Shell

def curvatureSum (n : ℕ) (Y : Vec → Pack) (x : Vec) :=
  ∑ I ∈ bundle n, density (x 0/x 1) (fun i => iter I (fun y => Y y i) x)

def rowEnergy (s : ℝ) (R : Lie.Rows) :=
  ∑ i, rowWeight s i * (normSq (R.1 i) + normSq (R.2 i))

def rowSum (n : ℕ) (R : Vec → Lie.Rows) (x : Vec) :=
  ∑ I ∈ bundle n, rowEnergy (x 0/x 1)
    (fun i => iter I (fun y => (R y).1 i) x,fun i => iter I (fun y => (R y).2 i) x)

theorem curvature_sum (s : ℝ) (Y : Pack) :
    density s Y = ∑ i : Fin 5, curvatureWeight s i.val * normSq (Y i) := by
  simp [Fin.sum_univ_succ,curvatureWeight,density]
  ring

theorem curvature_total (n : ℕ) (Y : Vec → Pack) (x : Vec) :
    packInputs.total (curvatureWeight (x 0/x 1)) n Y x = curvatureSum n Y x := by
  simp only [Inputs.total,sumSq,Finset.mul_sum,curvatureSum,curvature_sum]
  rw [Finset.sum_comm]
  rfl

theorem row_sum (s : ℝ) (R : Lie.Rows) :
    rowEnergy s R = ∑ i : Bool × Slot, equationWeight s i.2.val *
      normSq (if i.1 then R.1 i.2 else R.2 i.2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [rowEnergy,← Finset.sum_add_distrib,ite_true,Bool.false_eq_true,ite_false,
    ← mul_add]
  apply Finset.sum_congr rfl
  intro i _
  simp [rowWeight,equationWeight]

theorem row_total (n : ℕ) (R : Vec → Lie.Rows) (x : Vec) :
    rowInputs.total (equationWeight (x 0/x 1)) n R x = rowSum n R x := by
  simp only [Inputs.total,sumSq,Finset.mul_sum,rowSum,row_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  rintro ⟨b,i⟩ _
  cases b <;> rfl

variable {K : Set Vec}

theorem curvature_estimate (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y x, x ∈ K → ContDiffAt ℝ J.length Y x →
      x 1 ∈ Icc (1:ℝ) 2 → Band (x 0/x 1) →
      density (x 0/x 1) (Lie.lifted (words J) Y x) ≤ C * curvatureSum J.length Y x := by
  have hb (i : Fin 5) := packInputs.weighted (h:=i.val) (n:=J.length) (filtration J i) hc hk
  choose C hC hh using hb
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro Y x hx hy hv hs
  rw [curvature_sum,← curvature_total,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    hh i Y x hx (contDiffAt_pi.mp hy) hv hs _ (curvature_allowed hs)

theorem row_estimate (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R x, x ∈ K → ContDiffAt ℝ J.length R x →
      x 1 ∈ Icc (1:ℝ) 2 → Band (x 0/x 1) →
      rowEnergy (x 0/x 1) (Lie.transported (words J) R x) ≤ C * rowSum J.length R x := by
  have h (i : Bool × Slot) : Level rowInputs.scale J.length i.2.val
      (fun R x => rowInputs.field i (Lie.transported (words J) R) x) := by
    rcases i with ⟨b,i⟩
    cases b
    · exact (row_filtration J).right.get i
    · exact (row_filtration J).left.get i
  have hb (i : Bool × Slot) := rowInputs.weighted (h i) hc hk
  choose C hC hh using hb
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro R x hx hr hv hs
  have he : rowInputs.regular J.length R x := by
    rintro ⟨b,i⟩
    cases b
    · exact contDiffAt_pi.mp hr.snd i
    · exact contDiffAt_pi.mp hr.fst i
  rw [row_sum,← row_total,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hh i R x hx he hv hs _ (equation_allowed hs)

end Vacuum.Geometry.Spin.Spherical.Calc
