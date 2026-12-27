module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Four independent future null vectors with prescribed sum

Pointwise algebra in dimension four. The proof constructs a scaled
Lorentz frame adapted to a given timelike vector. In the adapted frame
four rational spatial unit vectors suffice. Their lengths agree, their
sum vanishes, and together with time their lifts are a basis. No choice
of a smooth frame in a neighborhood is assumed.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Global

/-- Coordinate space. The chart estimates use the supremum norm. -/
abbrev R4 := Fin 4 → ℝ

/-- A coordinate bilinear form, without any positivity assumption. -/
abbrev Bilinear4 := R4 →L[ℝ] R4 →L[ℝ] ℝ

/-- The coordinate symbol sends two velocities to a vector. -/
abbrev Symbol4 := R4 →L[ℝ] R4 →L[ℝ] R4

def mink (x y : R4) : ℝ := -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

def timeAxis : R4 := ![1,0,0,0]

/-- Signature (−,+,+,+) in a linearly transformed chart. -/
def Lorentzian (g : Bilinear4) : Prop :=
  ∃ A : R4 ≃L[ℝ] R4, ∀ x y, g (A x) (A y) = mink x y

/-- The reference timelike direction T orients the cone. -/
def FutureTimelike (g : Bilinear4) (T v : R4) : Prop := g v v < 0 ∧ g T v < 0

/-- Strict sign of the pairing automatically excludes velocity zero. -/
def FutureNull (g : Bilinear4) (T v : R4) : Prop := g v v = 0 ∧ g T v < 0

theorem FutureNull.ne_zero {g : Bilinear4} {T v : R4} (h : FutureNull g T v) : v ≠ 0 := by
  intro hv
  simpa [hv] using h.2

theorem mink_comm (x y : R4) : mink x y = mink y x := by unfold mink; ring

theorem Lorentzian.symm {g : Bilinear4} (hg : Lorentzian g) (x y : R4) :
    g x y = g y x := by
  obtain ⟨A,hA⟩ := hg
  obtain ⟨x, rfl⟩ := A.surjective x
  obtain ⟨y, rfl⟩ := A.surjective y
  rw [hA, hA, mink_comm]

@[simp] theorem mink_time_right (x : R4) : mink x timeAxis = -x 0 := by
  simp [mink,timeAxis]

@[simp] theorem mink_time_left (x : R4) : mink timeAxis x = -x 0 := by
  rw [mink_comm, mink_time_right]

theorem mink_sub_left (x y z : R4) : mink (x-y) z = mink x z - mink y z := by
  simp only [mink, Pi.sub_apply]
  ring

theorem mink_sub_right (x y z : R4) : mink x (y-z) = mink x y - mink x z := by
  simp only [mink, Pi.sub_apply]
  ring

theorem mink_smul_left (s : ℝ) (x y : R4) : mink (s • x) y = s * mink x y := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]
  ring

theorem mink_smul_right (s : ℝ) (x y : R4) : mink x (s • y) = s * mink x y := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]
  ring

/-- A timelike vector and a future nonzero causal vector in the same
time half-cone have strictly negative pairing. -/
theorem mink_strict_pair {x y : R4} (hx : mink x x < 0) (hy : mink y y ≤ 0)
    (hxt : 0 < x 0) (hyt : 0 < y 0) : mink x y < 0 := by
  have hsq : 0 ≤ x 0 ^ 2 * mink y y + y 0 ^ 2 * mink x x - 2 * x 0 * y 0 * mink x y := by
    unfold mink
    exact (by
      convert (add_nonneg (add_nonneg (sq_nonneg (x 0 * y 1 - y 0 * x 1))
        (sq_nonneg (x 0 * y 2 - y 0 * x 2))) (sq_nonneg (x 0 * y 3 - y 0 * x 3))) using 1
      ring)
  by_contra! hn
  linarith only [hsq, mul_neg_of_pos_of_neg (sq_pos_of_pos hyt) hx,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x 0)) hy,
    mul_nonneg (show 0 ≤ 2 * x 0 * y 0 by positivity) hn]

namespace LorentzFrame

/-- Reflection in the Minkowski orthogonal complement of d. -/
def reflect (d : R4) : R4 →ₗ[ℝ] R4 where
  toFun x := x - ((2 * mink x d) / mink d d) • d
  map_add' x y := by
    have hadd : mink (x+y) d = mink x d + mink y d := by
      simp only [mink, Pi.add_apply]
      ring
    rw [hadd, mul_add, add_div, add_smul]
    abel
  map_smul' t x := by
    rw [mink_smul_left, RingHom.id_apply, mul_left_comm (2 : ℝ), mul_div_assoc,
      smul_sub, smul_smul]

theorem reflect_apply (d x : R4) :
    reflect d x = x - ((2 * mink x d) / mink d d) • d := rfl

theorem reflect_involutive (d : R4) (hd : mink d d ≠ 0) :
    Function.Involutive (reflect d) := by
  intro x
  rw [reflect_apply, reflect_apply, mink_sub_left, mink_smul_left,
    div_mul_cancel₀ _ hd]
  have hs : 2 * (mink x d - 2 * mink x d) = -(2 * mink x d) := by ring
  rw [hs, neg_div, neg_smul]
  abel

theorem reflect_isometry (d : R4) (hd : mink d d ≠ 0) (x y : R4) :
    mink (reflect d x) (reflect d y) = mink x y := by
  rw [reflect_apply, reflect_apply, mink_sub_left, mink_smul_left,
    mink_sub_right, mink_sub_right, mink_smul_right, mink_smul_right,
    mink_comm d y]
  field_simp
  ring

/-- Use a reflection and a scalar to send the time axis to an arbitrary
timelike vector. Choosing the scalar's sign opposite to the given time
coordinate prevents a zero or null reflecting direction. -/
theorem adapt (u : R4) (hu : mink u u < 0) :
    ∃ A : R4 ≃L[ℝ] R4, ∃ k : ℝ, 0 < k ∧ A timeAxis = u ∧
      ∀ x y, mink (A x) (A y) = k * mink x y := by
  obtain ⟨r,hr,hsgn⟩ : ∃ r : ℝ, r ^ 2 = -mink u u ∧ r * u 0 ≤ 0 := by
    have h := Real.sq_sqrt (neg_nonneg.mpr hu.le)
    rcases le_total (u 0) 0 with hn|hp
    · exact ⟨_, h, mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hn⟩
    · exact ⟨-√(-mink u u), (neg_sq _).trans h,
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hp⟩
  have hr₀ : r ≠ 0 := by
    intro hr'
    rw [hr', zero_pow (by decide : 2 ≠ 0)] at hr
    linarith
  let d := u - r • timeAxis
  have hdd : mink d d = -2 * r ^ 2 + 2 * (r * u 0) := by
    unfold d
    rw [mink_sub_left, mink_sub_right, mink_sub_right,
      mink_smul_left, mink_smul_left, mink_smul_right, mink_smul_right,
      mink_time_right, mink_time_left, mink_time_right]
    norm_num [timeAxis]
    linarith
  have hd : mink d d ≠ 0 := ne_of_lt (by linarith only [hr,hu,hdd,hsgn])
  have hrd : 2 * mink (r • timeAxis) d = -(mink d d) := by
    rw [hdd]
    unfold d
    rw [mink_sub_right, mink_smul_left, mink_smul_left, mink_smul_right,
      mink_time_left, mink_time_right]
    norm_num [timeAxis]
    ring
  let D : R4 ≃ₗ[ℝ] R4 := LinearEquiv.smulOfUnit (Units.mk0 r hr₀)
  let S : R4 ≃ₗ[ℝ] R4 := LinearEquiv.ofInvolutive _ (reflect_involutive d hd)
  refine ⟨(D.trans S).toContinuousLinearEquiv, r ^ 2, sq_pos_of_ne_zero hr₀, ?_, ?_⟩
  · change reflect d (r • timeAxis) = u
    rw [reflect_apply, hrd, neg_div, div_self hd, neg_one_smul]
    unfold d
    abel
  · intro x y
    change mink (reflect d (r • x)) (reflect d (r • y)) = _
    rw [reflect_isometry d hd, mink_smul_left, mink_smul_right]
    ring

/-- Four rational null directions. Their spatial parts are proportional
to (±1,±2,±2), with an even number of minus signs. -/
def tetra : R4 ≃ₗ[ℝ] R4 where
  toFun z := ![(z 0 + z 1 + z 2 + z 3) / 4,
                (z 0 + z 1 - z 2 - z 3) / 12,
                (z 0 - z 1 + z 2 - z 3) / 6,
                (z 0 - z 1 - z 2 + z 3) / 6]
  invFun x := ![x 0 + 3*x 1 + 3/2*x 2 + 3/2*x 3,
                x 0 + 3*x 1 - 3/2*x 2 - 3/2*x 3,
                x 0 - 3*x 1 + 3/2*x 2 - 3/2*x 3,
                x 0 - 3*x 1 - 3/2*x 2 + 3/2*x 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' t x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv x := by ext i; fin_cases i <;> simp <;> ring

theorem tetra_sum : tetra 1 = timeAxis := by
  ext i
  fin_cases i <;> norm_num [tetra, timeAxis]

theorem tetra_null (i : Fin 4) : mink (tetra (Pi.single i 1)) (tetra (Pi.single i 1)) = 0 ∧
    0 < tetra (Pi.single i 1) 0 := by
  fin_cases i <;> norm_num [mink, tetra, Pi.single_apply]

end LorentzFrame

/-- Adapted frame for a Lorentzian coordinate metric. -/
theorem Lorentzian.adapt {g : Bilinear4} (hg : Lorentzian g) {u : R4} (hu : g u u < 0) :
    ∃ A : R4 ≃L[ℝ] R4, ∃ k : ℝ, 0 < k ∧ A timeAxis = u ∧
      ∀ x y, g (A x) (A y) = k * mink x y := by
  obtain ⟨A, hA⟩ := hg
  obtain ⟨w,rfl⟩ := A.surjective u
  rw [hA] at hu
  obtain ⟨B,k,hk,ht,hB⟩ := LorentzFrame.adapt w hu
  exact ⟨B.trans A, k, hk, congrArg A ht, fun x y => (hA _ _).trans (hB x y)⟩

/-- The four columns of B are future null, independent, and their sum
is precisely the given future timelike direction. -/
theorem Lorentzian.null_basis {g : Bilinear4} {T u : R4}
    (hg : Lorentzian g) (hT : g T T < 0) (hu : FutureTimelike g T u) :
    ∃ B : R4 ≃L[ℝ] R4, B 1 = u ∧ ∀ i, FutureNull g T (B (Pi.single i 1)) := by
  obtain ⟨A, k, hk, ht, hA⟩ := hg.adapt hu.1
  obtain ⟨t, rfl⟩ := A.surjective T
  rw [hA] at hT
  have htneg : mink t t < 0 := neg_of_mul_neg_right hT hk.le
  have htime : 0 < t 0 := by
    have hv := hu.2
    rw [← ht, hA, mink_time_right] at hv
    exact neg_neg_iff_pos.mp (neg_of_mul_neg_right hv hk.le)
  open LorentzFrame in
    refine ⟨tetra.toContinuousLinearEquiv.trans A, (congrArg A tetra_sum).trans ht, ?_⟩
  intro i
  have hn := LorentzFrame.tetra_null i
  change g (A (LorentzFrame.tetra _)) (A (LorentzFrame.tetra _)) = 0 ∧
    g (A t) (A (LorentzFrame.tetra _)) < 0
  rw [hA, hA, hn.1, mul_zero]
  exact ⟨rfl, mul_neg_of_pos_of_neg hk (mink_strict_pair htneg hn.1.le htime hn.2)⟩

end Vacuum.Global
