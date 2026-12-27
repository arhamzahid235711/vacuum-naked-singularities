module

public import Vacuum.Fixed.MetricControl
import Mathlib.Tactic.Ring

/-!
# Linear operators on actual fields

A row is linear because its value at each point is a linear function
of finitely many jets of the potential. Its coefficient array is
constructed from the preceding norm estimate.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal

structure LinearRecord (k : ℕ) (f : Coeff → ℝ → ℝ) : Prop where
  cont : ∀ v, ContinuousOn (f v) heights
  add : ∀ u v, EqOn (f (u+v)) (fun t => f u t + f v t) heights
  smul : ∀ a : ℝ, ∀ v, EqOn (f (a • v)) (fun t => a*f v t) heights
  coeff : ∀ v, ∃ x, Represents k x (f v)

variable {m k j : ℕ} {f : Coeff → ℝ → ℝ} {t : ℝ}

def LinearRecord.array (h : LinearRecord k f) (v : Coeff) := (h.coeff v).choose

theorem LinearRecord.record (h : LinearRecord k f) (v : Coeff) :
    Represents k (h.array v) (f v) := (h.coeff v).choose_spec

def LinearRecord.operator (h : LinearRecord k f) : Coeff →ₗ[ℝ] Coeff where
  toFun := h.array
  map_add' u v :=
    ((h.record _).congr (h.add u v)).unique ((h.record u).add (h.record v) (h.cont u) (h.cont v))
  map_smul' a v := ((h.record _).congr (h.smul a v)).unique ((h.record v).scale a)

theorem LinearRecord.apply (h : LinearRecord k f) (v : Coeff) :
    Represents k (h.operator v) (f v) := h.record _

theorem potential_add (u v : Coeff) : potential (u+v) = potential u + potential v := by
  rw [← sub_eq_iff_eq_add,← potential_sub,add_sub_cancel_right]

theorem potential_smul (a : ℝ) (u : Coeff) : potential (a • u) = a • potential u := by
  apply lp.ext
  funext i
  cases i with
  | zero => exact (mul_zero a).symm
  | succ i =>
    rw [potential,potential,map_smul]
    rfl

theorem series_add (hm : 2*j+3 ≤ m) (u v : Coeff) (ht : t ∈ heights) :
    series m j (u+v) t = series m j u t + series m j v t := by
  rw [← sub_eq_iff_eq_add,← series_sub hm _ _ ht,add_sub_cancel_right]

theorem series_smul (m j : ℕ) (a : ℝ) (v : Coeff) (t : ℝ) :
    series m j (a • v) t = a * series m j v t := by
  unfold series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [term,term,map_smul]
  exact mul_assoc _ _ _

theorem synth_add (hk : 7 ≤ k) (u v : Coeff) (ht : t ∈ heights) :
    (synthTwist k (u+v)).b t = (synthTwist k u).b t + (synthTwist k v).b t ∧
    (synthTwist k (u+v)).b₁ t = (synthTwist k u).b₁ t + (synthTwist k v).b₁ t ∧
    (synthTwist k (u+v)).b₂ t = (synthTwist k u).b₂ t + (synthTwist k v).b₂ t ∧
    (synthTwist k (u+v)).b₃ t = (synthTwist k u).b₃ t + (synthTwist k v).b₃ t := by
  simp only [synthTwist,potential_add]
  exact ⟨series_add (m := k+4) (j := 1) (by omega) _ _ ht,series_add (m := k+4) (j := 2) (by omega) _ _ ht,
    series_add (m := k+4) (j := 3) (by omega) _ _ ht,series_add (m := k+4) (j := 4) (by omega) _ _ ht⟩

theorem synth_smul (k : ℕ) (a : ℝ) (v : Coeff) (t : ℝ) :
    (synthTwist k (a • v)).b t = a * (synthTwist k v).b t ∧
    (synthTwist k (a • v)).b₁ t = a * (synthTwist k v).b₁ t ∧
    (synthTwist k (a • v)).b₂ t = a * (synthTwist k v).b₂ t ∧
    (synthTwist k (a • v)).b₃ t = a * (synthTwist k v).b₃ t := by
  simp only [synthTwist,potential_smul,series_smul,and_self]

end Vacuum.Fixed.Zonal
