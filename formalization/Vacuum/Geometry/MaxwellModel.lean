module

public import Vacuum.Geometry.TwoForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The two-form current in an orthonormal model frame. The three electric
and three magnetic entries determine the full skew map. Their energy is
the time component of the current and the squared spatial flux is at
most its square.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

abbrev Spatial := Fin 3 → ℝ

def space (v : Vec) : Spatial := ![v 1,v 2,v 3]
def sqSpace (v : Spatial) : ℝ := (v 0)^2 + (v 1)^2 + (v 2)^2
def innerSpace (u v : Spatial) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def crossSpace (u v : Spatial) : Spatial :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem sqSpace_nonneg (u : Spatial) : 0 ≤ sqSpace u := by unfold sqSpace; positivity

theorem sqSpace_zero (u : Spatial) : sqSpace u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold sqSpace at h
    ext i
    fin_cases i <;> simp <;> apply sq_eq_zero_iff.mp <;>
      linarith [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]
  · rintro rfl
    simp [sqSpace]

theorem lagrange_identity (u v : Spatial) :
    innerSpace u v ^ 2 + sqSpace (crossSpace u v) = sqSpace u * sqSpace v := by
  simp [innerSpace, sqSpace, crossSpace]
  ring

theorem spatial_cauchy (u v : Spatial) : innerSpace u v ^ 2 ≤ sqSpace u * sqSpace v := by
  rw [← lagrange_identity]
  exact le_add_of_nonneg_right (sqSpace_nonneg _)

def FutureCausal (v : Vec) : Prop :=
  0 ≤ v 0 ∧ sqSpace (space v) ≤ (v 0)^2

theorem minkowski_time_space (u v : Vec) :
    minkowski u v = -(u 0 * v 0) + innerSpace (space u) (space v) := by
  simp [minkowski_apply, Fin.sum_univ_four, sign, innerSpace, space]
  ring

/-- Explicit bounds against a future multiplier with timelike margin.
The second hypothesis bounds the Euclidean spatial length of u. -/
theorem FutureCausal.flux_bounds {v : Vec} (hv : FutureCausal v) (u : Vec)
    {r : ℝ} (hr : 0 ≤ r) (hu : sqSpace (space u) ≤ r^2) :
    (u 0 - r) * v 0 ≤ -minkowski v u ∧ -minkowski v u ≤ (u 0 + r) * v 0 := by
  have h := (spatial_cauchy (space v) (space u)).trans
    (mul_le_mul hv.2 hu (sqSpace_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at h
  have ha := abs_le_of_sq_le_sq h (mul_nonneg hv.1 hr)
  rw [minkowski_time_space]
  constructor <;> linarith [abs_le.mp ha]

namespace Lorentz

def electric (A : Operator) : Spatial :=
  ![A (axis 0) 1,A (axis 0) 2,A (axis 0) 3]

def magnetic (A : Operator) : Spatial :=
  ![A (axis 2) 3,A (axis 3) 1,A (axis 1) 2]

def modelEnergy (A : Operator) : ℝ :=
  (sqSpace (electric A) + sqSpace (magnetic A)) / 2

theorem modelEnergy_nonneg (A : Operator) : 0 ≤ modelEnergy A :=
  div_nonneg (add_nonneg (sqSpace_nonneg _) (sqSpace_nonneg _)) (by norm_num)

namespace Skew

variable {A : Operator} (h : flat.Skew 0 A)
include h

theorem model_flip (i j : Fin 4) :
    sign j * A (axis i) j = -(sign i * A (axis j) i) := by
  have e := h (axis i) (axis j)
  change minkowski _ _ + minkowski _ _ = 0 at e
  rw [minkowski_symm (axis i), minkowski_axis, minkowski_axis] at e
  exact eq_neg_of_add_eq_zero_left e

theorem model_diag (i : Fin 4) : A (axis i) i = 0 := by
  have e := h.model_flip i i
  have hs : sign i ≠ 0 := by simp [sign]; split <;> norm_num
  exact (mul_eq_zero.mp (show sign i * A (axis i) i = 0 by linarith)).resolve_left hs

theorem model_entries :
    A (axis 1) 0 = A (axis 0) 1 ∧ A (axis 2) 0 = A (axis 0) 2 ∧
    A (axis 3) 0 = A (axis 0) 3 ∧ A (axis 1) 3 = - A (axis 3) 1 ∧
    A (axis 2) 1 = - A (axis 1) 2 ∧ A (axis 3) 2 = - A (axis 2) 3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [sign] using h.model_flip 1 0
  · simpa [sign] using h.model_flip 2 0
  · simpa [sign] using h.model_flip 3 0
  · simpa [sign] using h.model_flip 1 3
  · simpa [sign] using h.model_flip 2 1
  · simpa [sign] using h.model_flip 3 2

theorem model_energy_zero : modelEnergy A = 0 ↔ A = 0 := by
  constructor
  · intro hz
    have e : electric A = 0 :=
      (sqSpace_zero _).mp (by
        unfold modelEnergy at hz
        linarith [sqSpace_nonneg (electric A),sqSpace_nonneg (magnetic A)])
    have b : magnetic A = 0 :=
      (sqSpace_zero _).mp (by
        unfold modelEnergy at hz
        linarith [sqSpace_nonneg (electric A),sqSpace_nonneg (magnetic A)])
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h.model_entries
    have e1 : A (axis 0) 1 = 0 := congrFun e 0
    have e2 : A (axis 0) 2 = 0 := congrFun e 1
    have e3 : A (axis 0) 3 = 0 := congrFun e 2
    have b1 : A (axis 2) 3 = 0 := congrFun b 0
    have b2 : A (axis 3) 1 = 0 := congrFun b 1
    have b3 : A (axis 1) 2 = 0 := congrFun b 2
    have he (i : Fin 4) : A (axis i) = 0 := by
      ext j
      fin_cases i <;> fin_cases j <;>
        simp [h.model_diag,h1,h2,h3,h4,h5,h6,e1,e2,e3,b1,b2,b3]
    apply ContinuousLinearMap.ext
    intro v
    rw [← vec_expand v]
    simp [he]
  · intro e
    simp [e,modelEnergy,sqSpace,electric,magnetic]

theorem model_trace :
    operatorTrace (A.comp A) = 2 * (sqSpace (electric A) - sqSpace (magnetic A)) := by
  have e (i : Fin 4) :
      A (A (axis i)) i = -sign i * minkowski (A (axis i)) (A (axis i)) := by
    have d := h (A (axis i)) (axis i)
    change minkowski _ _ + minkowski _ _ = 0 at d
    rw [minkowski_axis] at d
    rw [eq_neg_of_add_eq_zero_right d, neg_mul_neg, ← mul_assoc, sign_mul_sign, one_mul]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h.model_entries
  simp [operatorTrace, Fin.sum_univ_four, e, minkowski_apply, sign, h.model_diag,
    h1,h2,h3,h4,h5,h6, sqSpace, electric, magnetic]
  ring

theorem model_current_time :
    stressCurrent A (axis 0) 0 = modelEnergy A := by
  have e := h.current_pair (axis 0) (axis 0)
  unfold stress at e
  change minkowski _ _ = -(minkowski _ _ + minkowski _ _ * _ / 4) at e
  rw [minkowski_axis, h.model_trace, minkowski_axis, minkowski_apply] at e
  simp [sign,axis_apply,Fin.sum_univ_four,h.model_diag,sqSpace,electric,magnetic] at e
  unfold modelEnergy
  simp [sqSpace,electric,magnetic]
  linarith

theorem model_current_space :
    space (stressCurrent A (axis 0)) = -crossSpace (electric A) (magnetic A) := by
  have e (i : Fin 4) := h.current_pair (axis 0) (axis i)
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h.model_entries
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have hflat : flat.g 0 = minkowski := rfl
  simp only [stress,hflat,minkowski_axis] at e1 e2 e3
  simp [minkowski_apply, Fin.sum_univ_four, sign, h.model_diag, h4,h5,h6] at e1 e2 e3
  ext i
  fin_cases i <;> simp [space,crossSpace,electric,magnetic] <;> linarith

theorem model_current_causal : FutureCausal (stressCurrent A (axis 0)) := by
  rw [FutureCausal, h.model_current_time, h.model_current_space]
  refine ⟨modelEnergy_nonneg _,?_⟩
  have e := lagrange_identity (electric A) (magnetic A)
  have hneg (v : Spatial) : sqSpace (-v) = sqSpace v := by simp [sqSpace]
  rw [hneg,modelEnergy]
  nlinarith [sq_nonneg (innerSpace (electric A) (magnetic A)),
    sq_nonneg (sqSpace (electric A) - sqSpace (magnetic A))]

end Skew
end Lorentz
end Vacuum.Geometry
