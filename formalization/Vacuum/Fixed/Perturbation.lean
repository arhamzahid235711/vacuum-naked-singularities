module

public import Vacuum.Fixed.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The perturbation in (14)

Keep separate the estimates for changing the metric, for changing the
finite projections, and for transforming the smooth target. Only the
last step uses the size of the target. No small operator norm for the
full difference of composition and identity on H^k is assumed.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Fixed.Charts

variable {T : Charts} {n : ℕ} {p t : ℝ}

/-- p controls the metric error and t the angular relabelling error,
with constants depending on the order and cutoff absorbed. Estimates
on the transformed first curl are needed only on its low band. -/
structure Near (T : Charts) (n : ℕ) (p t : ℝ) : Prop where
  p_nonneg : 0 ≤ p
  t_nonneg : 0 ≤ t
  metricB : ∀ h, ‖T.B h - roundB h‖ ≤ p * ‖h‖
  metricA : ∀ h, ‖project n (T.back.symm (T.A h - roundA h))‖ ≤ p * ‖h‖
  anglesA : ∀ h, ‖project n (T.back.symm (roundA h) - roundA h)‖ ≤ t * ‖h‖
  anglesL : ∀ L : Band (n+1), ‖T.back (extend L) - extend L‖ ≤ t * ‖L‖

private theorem norm_triangle {X : Type*} [NormedAddCommGroup X] (x y z : X) :
    ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem Near.rows_bound (H : T.Near n p t) (u : Unknown n) :
    ‖T.rows u - roundIso n u‖ ≤ (p+t) * ‖u‖ := by
  rw [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub]
  constructor
  · change ‖T.B u.1 - T.back (extend u.2) - (roundB u.1 - extend u.2)‖ ≤ _
    rw [sub_sub_sub_comm, add_mul]
    exact (norm_sub_le_of_le (H.metricB u.1) (H.anglesL u.2)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le u) H.p_nonneg)
        (mul_le_mul_of_nonneg_left (norm_snd_le u) H.t_nonneg))
  · change ‖project n (T.back.symm (T.A u.1)) - low n u.1‖ ≤ _
    have h₁ := H.metricA u.1
    have h₂ := H.anglesA u.1
    rw [map_sub, project_sub] at h₁
    rw [project_sub, project_roundA] at h₂
    calc
      _ ≤ _ := (norm_triangle _ (project n (T.back.symm (roundA u.1))) _)
      _ ≤ p * ‖u.1‖ + t * ‖u.1‖ := add_le_add h₁ h₂
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_left (norm_fst_le u) (add_nonneg H.p_nonneg H.t_nonneg)

/-- The prescribed h is the smooth one, including its amplitude.
The estimate has no quantifier over arbitrary high data. -/
def TargetBound (T : Charts) (n : ℕ) (z : Coeff) (t s : ℝ) : Prop :=
  ‖T.back (high (n+1) (roundB z)) - high (n+1) (roundB z)‖ ≤ t * s

variable {s : ℝ} {z : Coeff}

theorem TargetBound.rhs_bound (ht : T.TargetBound n z t s) :
    ‖T.rhs n z - roundIso n (roundSeed n z)‖ ≤ t * s := by
  rw [roundIso_apply, roundRows_seed, rhs, Prod.mk_sub_mk, sub_self,
    Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  exact ht

theorem Near.seed_error (H : T.Near n p t) (hz : ‖z‖ ≤ s)
    (ht : T.TargetBound n z t s) :
    ‖T.rhs n z - T.rows (roundSeed n z)‖ ≤ 3 * (p+t) * s := by
  have h₁ := ht.rhs_bound
  have h₂ := H.rows_bound (roundSeed n z)
  rw [norm_sub_rev] at h₂
  have h₃ := (roundSeed_bound n z).trans (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2))
  have hs := (norm_nonneg _).trans hz
  calc
    _ ≤ _ := norm_triangle _ (roundIso n (roundSeed n z)) _
    _ ≤ t * s + (p+t) * (2*s) := add_le_add h₁
      (h₂.trans (mul_le_mul_of_nonneg_left h₃ (add_nonneg H.p_nonneg H.t_nonneg)))
    _ ≤ _ := by nlinarith [H.p_nonneg]

end Vacuum.Fixed.Charts
