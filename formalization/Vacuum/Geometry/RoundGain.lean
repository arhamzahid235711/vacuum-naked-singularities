module

public import Vacuum.Geometry.RoundCasimir
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
One full round rotation gained from the exact divergence system,
in either direction. The only qualitative point-at-infinity input
is boundedness of scalar components of finite Lie words in this
dyad, as holds for smooth sections on the whole sphere.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex

variable {m : ℝ} {f : Section} {n : ℕ} {I : List Direction}

def rotationEnergy (m : ℝ) (f : Section) := ∑ i, mass (lie (basis i) m f)

def regularSphere (n : ℕ) (m : ℝ) (f : Section) :=
  (∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) f z) ∧
  ∀ I : List Direction, I.length ≤ n+1 → ∃ B, ∀ z, ‖lift I m f z‖ ≤ B

theorem lift_regular (I : List Direction) (m : ℝ) {z : Point} {k : ℕ}
    (h : ContDiffAt ℝ n f z) (hi : k + I.length ≤ n) :
    ContDiffAt ℝ k (lift I m f) z := by
  induction I generalizing k with
  | nil => exact h.of_le (Nat.cast_le.mpr hi)
  | cons b I ih =>
    simp only [List.length_cons] at hi
    apply lie_regular
    rw [← Nat.cast_succ]
    exact ih (by omega)

theorem admissible_of_lie (hr : ∀ z, ContDiffAt ℝ 2 f z)
    (hb : ∃ B, ∀ z, ‖f z‖ ≤ B) (hl : ∀ i, ∃ B, ∀ z, ‖lie (basis i) m f z‖ ≤ B) :
    admissible m f := by
  obtain ⟨A,hA⟩ := hb
  choose B hB using hl
  let C := Real.sqrt (∑ i, (B i)^2)
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨max A C,hr,fun z => (hA z).trans (le_max_left _ _),?_⟩
  intro i z
  have he : weight z ^ 2 * gradient m f z ≤ C^2 := by
    apply le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg m) (normSq_nonneg (f z))))
    unfold C
    rw [← casimir,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact Finset.sum_le_sum fun j _ => (normSq_eq_norm_sq _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (hB j z) 2)
  have hh : ‖cov m i f z‖^2 ≤ gradient m f z := by
    rw [← normSq_eq_norm_sq]
    fin_cases i
    · exact le_add_of_nonneg_right (normSq_nonneg _)
    · exact le_add_of_nonneg_left (normSq_nonneg _)
  have hm : (weight z * ‖cov m i f z‖)^2 ≤ C^2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans he
  have hv : weight z * ‖cov m i f z‖ ≤ C := le_of_sq_le_sq hm hc
  rw [scale,← div_eq_mul_inv,le_div_iff₀' (weight_pos _)]
  exact hv.trans (le_max_right _ _)

theorem regularSphere.enough (h : regularSphere n m f) : regularThrough n m f := by
  intro I hi
  apply admissible_of_lie
  · intro z
    exact_mod_cast lift_regular I m (k:=2) (h.1 z) (by omega)
  · exact h.2 I (by omega)
  · intro i
    exact h.2 (basis i::I) (Nat.succ_le_succ hi)

theorem extra_rotation {M : Lorentz} {E : Tetrad} {a : Slot} {u v : ℝ}
    (h : ∀ z, OpticalAt M E (place u v z)) (hv : M.IsVacuum)
    (ha : Normal a) (hu : u < v) (hr : regularSphere n 2 (shear M E a u v))
    (ht : regularSphere n 0 (scalar M E a u v)) (hi : I.length ≤ n) :
    let S := lift I 2 (shear M E a u v)
    let T := lift I 0 (scalar M E a u v)
    let R := lift I 1 (source M E a u v)
    finite R ∧
    rotationEnergy 2 S ≤ 4*(rotationEnergy 0 T + mass R) ∧
    rotationEnergy 0 T ≤ 2*(rotationEnergy 2 S + mass R) := by
  have hs := hr.enough I hi
  have hw := ht.enough I hi
  have he := estimates hs hw (lift_relation (codazzi h hv ha hu) hr.enough ht.enough hi)
  refine ⟨he.1,?_,?_⟩
  · rw [rotationEnergy,rotationEnergy,rotation_sum hs,rotation_sum hw]
    linarith only [he.2.1,energy_nonneg 2 (lift I 2 (shear M E a u v))]
  · rw [rotationEnergy,rotationEnergy,rotation_sum hs,rotation_sum hw]
    linarith only [he.2.2,mass_nonneg (lift I 2 (shear M E a u v))]

end Vacuum.Geometry.Spin.Spherical.Round
