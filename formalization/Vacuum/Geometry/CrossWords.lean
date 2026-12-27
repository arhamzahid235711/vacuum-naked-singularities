module

public import Vacuum.Geometry.CrossPrimitive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The signed transport inequality on complete incoming coordinate
segments after all ordinary conormal commutations. The position of
the initial point may depend on both v and the angle. Derivatives
of the field there are evaluated before restriction.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Filter MeasureTheory Complex

def incomingLine (x : Vec) (t : ℝ) := separate.symm (t,(separate x).2)

theorem incomingLine_point (x : Vec) (t : ℝ) : incomingLine x t = ![t,x 1,x 2,x 3] := by
  rw [incomingLine,separate_apply,separate_symm]
  rfl

@[simp] theorem incomingLine_zero (x : Vec) (t : ℝ) : incomingLine x t 0 = t := by
  rw [incomingLine_point]
  rfl

@[simp] theorem incomingLine_self (x : Vec) : incomingLine x (x 0) = x := by
  rw [incomingLine_point]
  funext i
  fin_cases i <;> rfl

theorem incomingLine_derivative (x : Vec) (t : ℝ) : HasDerivAt (incomingLine x) (axis 0) t := by
  have he : incomingLine x = fun s => incomingLine x 0 + s • axis 0 := by
    funext s i
    fin_cases i <;> simp [incomingLine_point]
  rw [he]
  simpa using ((hasDerivAt_id' t).smul_const (axis 0)).const_add (incomingLine x 0)

theorem incomingLine_continuous (x : Vec) : Continuous (incomingLine x) :=
  continuous_iff_continuousAt.mpr fun t => (incomingLine_derivative x t).continuousAt

variable {n : ℕ} {f : Scalar} {S : Set Vec} {x : Vec} {a : ℝ} {I : List Slot}

def crossWeight (S : Set Vec) (n : ℕ) (f : Scalar) :=
  S.indicator (weightedSum n (5/6) (normal f))

theorem crossWeight_nonneg (S : Set Vec) (n : ℕ) (f : Scalar) : 0 ≤ crossWeight S n f :=
  fun x => indicator_nonneg (fun _ _ => weightedSum_nonneg ..) x

theorem RayDomain.cross_word (h : RayDomain n S f) (ha : a ≤ x 0)
    (hh : MapsTo (incomingLine x) (Icc a (x 0)) S)
    (hi : Integrable (fiber (crossWeight S n f) (separate x).2) volume) (hl : I.length ≤ n) :
    normSq (iter I f x) ≤ 2 * normSq (iter I f (incomingLine x a)) +
      2 * (crossFactor * (4^n * across (crossWeight S n f) x)) := by
  let Y := iter I f ∘ incomingLine x
  let Z := normal (iter I f) ∘ incomingLine x
  have hv (t : ℝ) (ht : t ∈ Icc a (x 0)) : ContDiffAt ℝ 1 (iter I f) (incomingLine x t) :=
    iter_reg I (h.smooth _ (hh ht)) (n:=1) (by omega)
  have hd (t : ℝ) (ht : t ∈ Icc a (x 0)) : HasDerivAt Y (Z t) t :=
    ((hv t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ (incomingLine_derivative x t)
  have hg : ContinuousOn Z (Icc a (x 0)) := fun t ht =>
    (((normal_reg (hv t ht) (n:=0) (by simp)).continuousAt).comp
      (incomingLine_continuous x).continuousAt).continuousWithinAt
  have he : ‖Y (x 0) - Y a‖^2 ≤ crossFactor *
      ∫ t, (4:ℝ)^n * fiber (crossWeight S n f) (separate x).2 t := by
    apply cross_primitive ha (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Ioo_subset_Icc_self ht)) hg.integrableOn_Icc (hi.const_mul _)
      (fun _ => mul_nonneg (by positivity) (crossWeight_nonneg S n f _))
    intro t ht hn d
    have h0 : incomingLine x t 0 ≠ 0 := by simpa using hn
    have ht' := hh ht
    have hp := h.annulus _ ht' h0
    have hz : mag (5/6) (incomingLine x t) * ‖Z t‖^2 ≤
        (4:ℝ)^n * fiber (crossWeight S n f) (separate x).2 t := by
      change _ ≤ (4:ℝ)^n * crossWeight S n f (incomingLine x t)
      rw [crossWeight,indicator_of_mem ht',weightedSum,mul_left_comm ((4:ℝ)^n)]
      rw [← normSq_eq_norm_sq]
      exact mul_le_mul_of_nonneg_left (normal_word_le (h.smooth _ ht') hl) (mag_nonneg ..)
    simpa only [incomingLine_zero] using cross_young hp d _ _ hz
  rw [integral_const_mul] at he
  change ‖Y (x 0)-Y a‖^2 ≤ crossFactor * (4^n * across (crossWeight S n f) x) at he
  simp only [Y,Function.comp_apply,incomingLine_self] at he
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq]
  linarith only [Primitive.split_square (iter I f x) (iter I f (incomingLine x a)),he]

end Vacuum.Geometry.Spin.Spherical.Calc
