module

public import Vacuum.Geometry.ConormalBudget
public import Vacuum.Geometry.ProjectedCorrection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The remaining derivative in the corrected first equation has exactly
the conormal and angular budget of (10), without ∂v at order n+1.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Repair

open Complex Set Shell

def derivativeCost (n : ℕ) (P : Scalar) (x : Vec) :=
  sumSq n P x + sumSq n (du 0 P) x + sumSq n (du 2 P) x + sumSq n (du 3 P) x

theorem derivativeCost_nonneg (n : ℕ) (P : Scalar) (x : Vec) : 0 ≤ derivativeCost n P x :=
  add_nonneg (add_nonneg (add_nonneg (sumSq_nonneg ..) (sumSq_nonneg ..))
    (sumSq_nonneg ..)) (sumSq_nonneg ..)

variable {K : Set Vec}

theorem projected_budget (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch)
    (i : Slot) (hi : i ≠ 1) :
    Budget (test J.length) K (derivativeCost J.length) (fun P => du i (scalarWord J P)) := by
  apply (scalar_projected (scalar_bound J) i).budget hc hk (derivativeCost_nonneg _)
  rintro _ ⟨I,hI,he⟩ P x
  have h₀ := sumSq_nonneg J.length P x
  have h₁ := sumSq_nonneg J.length (du 0 P) x
  have h₂ := sumSq_nonneg J.length (du 2 P) x
  have h₃ := sumSq_nonneg J.length (du 3 P) x
  unfold derivativeCost
  rcases he with rfl|rfl
  · linarith [sumSq_ge hI P x]
  · have hj := sumSq_ge hI (du i P) x
    fin_cases i <;> first | exact (hi rfl).elim | linarith!

theorem conormal_eq (P : Scalar) (x : Vec) :
    conormalSquare P x = normSq (du 0 P x) + normSq (du 2 P x) + normSq (du 3 P x) := by
  rw [← normal_u]
  simp only [conormalSquare,normSq_mul,U,normSq_ofReal,normal,sq]
  rfl

theorem derivative_budget (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P x, x ∈ K → test J.length P x →
      conormalSquare (scalarWord J P) x ≤ C * derivativeCost J.length P x := by
  obtain ⟨C,hC,hh⟩ := (projected_budget J hc hk 0 (by decide)).add
    (projected_budget J hc hk 2 (by decide))
  obtain ⟨B,hB,hb⟩ := projected_budget J hc hk 3 (by decide)
  refine ⟨C+B,add_nonneg hC hB,fun P x hx hr => ?_⟩
  rw [conormal_eq,add_mul]
  exact add_le_add (hh P x hx hr) (hb P x hx hr)

/-- The vector m in the physical frame may have a nonzero incoming
component. The coefficient assumptions control it in the conormal basis. -/
theorem m_budget (J : List Mode) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P x, x ∈ K → test J.length P x →
      ∀ {M : Lorentz} {E : Tetrad} {V : Polar} {δ B : ℝ},
        ChartAt M E (coord 0) (coord 1) x →
        SmallGeometry M E (coord 0) (coord 1) x V δ →
        δ ≤ B → AngularBound E x B →
        x 1 ^ 2 * normSq (mD E x (scalarWord J P)) ≤
          C * B^2 * derivativeCost J.length P x := by
  obtain ⟨D,hD,hd⟩ := derivative_budget J hc hk
  refine ⟨16*D,by positivity,fun P x hx hr M E V δ B hm he hh ha => ?_⟩
  apply (hm.m_bound he hh ha _).trans
  apply (mul_le_mul_of_nonneg_left (hd P x hx hr) (by positivity : 0 ≤ 16*B^2)).trans_eq
  ring

end Vacuum.Geometry.Spin.Spherical.Calc.Repair
