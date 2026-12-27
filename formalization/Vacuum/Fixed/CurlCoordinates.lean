module

public import Vacuum.Fixed.Hodge
public import Vacuum.Fixed.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Round and coexact coordinates in the projected equations

The first round curl has order k+2. For a field of order k+3 this
gives exactly the change of radius in CurlRadius. The operators
roundA and roundB are recorded at order k, as in Projection.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal
open Meridian

def VectorRepresents (m : ℕ) (v : Coeff) (b : ℝ → ℝ) : Prop :=
  ∀ i, v i = freq (i+1) ^ m * vectorMoment b i

variable {m k : ℕ} {v x : Coeff} {z u : Twist}

theorem represents_iff {f : ℝ → ℝ} :
    Represents m v f ↔ ∀ i, v i = freq i ^ m * moment f (2*i) := by
  refine ⟨fun h => h.coordinate,fun h i => ?_⟩
  rw [unweight_apply,h,inv_mul_cancel_left₀ (pow_pos (freq_pos i) m).ne']

theorem VectorRepresents.unique {b : ℝ → ℝ} (h : VectorRepresents m v b)
    (g : VectorRepresents m x b) : v = x :=
  lp.ext (funext fun i => (h i).trans (g i).symm)

theorem Twist.Regular.toCurl_iff (h : z.Regular) :
    Represents m (addMeanZero (toCurl v)) z.A ↔ VectorRepresents (m+1) v z.b := by
  rw [represents_iff]
  have he (i : ℕ) : addMeanZero (toCurl v) (i+1) =
      freq (i+1)^m * moment z.A (degree i) ↔
      v i = freq (i+1)^(m+1) * vectorMoment z.b i := by
    change curlScale i * v i = _ ↔ _
    have ha := root_pos i
    have hb := freq_pos (i+1)
    rw [h.hodge,root_scale,pow_succ]
    field_simp
  constructor
  · intro hv i
    exact (he i).mp (hv (i+1))
  intro hv i
  cases i with
  | zero => rw [addMeanZero_zero,Nat.mul_zero,h.mean,mul_zero]
  | succ i => exact (he i).mpr (hv i)

theorem Twist.Regular.fromCurl_iff (h : z.Regular) :
    Represents m (addMeanZero x) z.A ↔ VectorRepresents (m+1) (fromCurl x) z.b := by
  rw [← h.toCurl_iff,rightCurl]

/-- Hodge inversion is injective on the actual invariant fields. -/
theorem twist_unique (h : z.Regular) (g : u.Regular) (hi : z.Odd) (gi : u.Odd)
    (hx : Represents m (addMeanZero x) z.A) (hy : Represents m (addMeanZero x) u.A) :
    EqOn z.b u.b heights := by
  apply h.unique g
  have hc : ContinuousOn (fun t => z.A t-u.A t) heights := h.a_cont.sub g.a_cont
  have hd (t) (ht : |t| ≤ 1) : z.A (-t)-u.A (-t) = z.A t-u.A t := by
    rw [(h.even hi).1 t ht,(g.even gi).1 t ht]
  have hh := even_unique hc hd (fun i => by
    rw [moment_sub h.a_cont g.a_cont,← hx i,← hy i,sub_self])
  exact fun t ht => sub_eq_zero.mp (hh t ht)

theorem roundA_represents {f : ℝ → ℝ} (a : Represents (k+2) (addMeanZero x) f) :
    Represents k (roundA x) f := by
  intro i
  rw [← a i,unweight_apply,unweight_apply,pow_add]
  cases i with
  | zero => simp [roundA]
  | succ i =>
    rw [roundA,addMeanZero_succ,addMeanZero_succ,lower_apply,lower_apply]
    ring

theorem Twist.Regular.roundB_represents (h : z.Regular)
    (a : Represents (k+2) (addMeanZero x) z.A) : Represents k (roundB x) z.B := by
  intro i
  rw [h.multiplier,level_even,← a i,unweight_apply,unweight_apply,pow_add,freq_sq]
  cases i with
  | zero => simp
  | succ i =>
    rw [roundB_succ,addMeanZero_succ,shift,mul_inv_rev]
    ring

/-- The geometric first and third derivatives have precisely the
round weighted coefficients used by the block operator. -/
theorem Twist.Regular.round_rows (h : z.Regular) (a : VectorRepresents (k+3) v z.b) :
    Represents k (roundA (toCurl v)) z.A ∧ Represents k (roundB (toCurl v)) z.B := by
  have he := (h.toCurl_iff (m := k+2)).mpr a
  exact ⟨roundA_represents he,h.roundB_represents he⟩

end Vacuum.Fixed.Zonal
