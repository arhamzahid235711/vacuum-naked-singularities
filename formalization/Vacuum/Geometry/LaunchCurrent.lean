module

public import Vacuum.Geometry.LaunchHigh
public import Vacuum.Geometry.WedgeFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise current bounds on the initial doubled annulus, before
angular localization. At this step there is no loss from the singular
volume density used in the bulk estimate. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
  {m n : ℕ} {e c B A : ℝ} {x : Vec}

theorem field_le_square (hx : Annular x) :
    fieldSum n (W M E) x ≤ squareSum n M E x := by
  unfold fieldSum Inputs.total squareSum
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sumSq_nonneg ..) ?_
  unfold equationWeight
  split_ifs
  · exact hx.band.pow_upper.trans hx.band.unit
  exact le_rfl

theorem Trial.correction_price (hm : m+1 ≤ n) :
    Priced (Trial.base n) (fun p => sumSq m (correction p.M p.E) p.x) := by
  have hh := (Trial.connection hm .Cbar).mul (Trial.connection hm .Bm)
  simp only [mul_zero] at hh
  exact hh.price Trial.compact_mem

def faceCost (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  squareSum n M E x + sumSq n (correction M E) x

theorem face_cost (hm : m+2 ≤ n) : Priced (Trial.base n) (fun p => faceCost m p.M p.E p.x) :=
  (square_price hm).add (Trial.correction_price (by omega))

theorem boundary_upper (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec}, x ∈ RatioBand.full →
      ClassicalAt M E n x → GeometrySmall (low n) M E x (1/32) → ∀ C : Cutoff,
      M.volumeDensity x * hierarchy n C M E x 1 ≤ K*faceCost n M E x ∧
      ∀ t ∈ Icc (-1:ℝ) (1/3),
        M.volumeDensity x * |sloped t (hierarchy n C M E x)| ≤ K*faceCost n M E x := by
  obtain ⟨L,hL,hl⟩ := mass_comparison n (RatioBand.compact _ _) RatioBand.included
  have hp := zero_le_one.trans hL
  refine ⟨256*(2*L),by positivity,?_⟩
  intro M E x hx h hg C
  have hd := hg.density_upper h.toNormalizedAt
  obtain ⟨hv,hu⟩ := v_mass h.toNormalizedAt n C
  have hh : hierarchyMass n C M E x ≤ L * faceCost n M E x :=
    (hl hx h C).2.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (field_le_square h.annulus) _) hp)
  have ht := (hv.trans hu).trans hh
  have hm : M.volumeDensity x ≤ 256 := hd
  rw [mul_assoc,mul_assoc]
  constructor
  · exact mul_le_mul hm (hu.trans (hh.trans (le_mul_of_one_le_left ht (by norm_num)))) hv
      (by norm_num)
  intro t h'
  have hs := sloped_mass h hg (by norm_num) C h'
  exact mul_le_mul hm (hs.trans (mul_le_mul_of_nonneg_left hh (by norm_num))) (abs_nonneg _)
    (by norm_num)

theorem first_boundary (n : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {M E f z c e}, First n M E f z c e → e ≤ δ →
      ∀ x ∈ first c, x 0 ≠ 0 → ∀ C : Cutoff,
      M.volumeDensity x * hierarchy n C M E x 1 ≤ K*e^2 ∧
      ∀ t ∈ Icc (-1:ℝ) (1/3),
        M.volumeDensity x * |sloped t (hierarchy n C M E x)| ≤ K*e^2 := by
  obtain ⟨L,hL,hl⟩ := boundary_upper n
  obtain ⟨A,hA,ha⟩ := face_cost (m:=n) (n:=n+3) (by omega)
  obtain ⟨D,hD,hd⟩ := OffFront.geometry (m:=low n) (n:=n+3) (by have := low_le n; omega)
  refine ⟨min 1 ((1/32)/(1+D)),L*A,by positivity,by positivity,?_⟩
  intro M E f z c e q he x hx hu C
  obtain ⟨hs,ht⟩ := le_min_iff.mp he
  have hp := (le_div_iff₀ (by positivity : 0 < 1+D)).mp ht
  have hh : D*e^2 ≤ (1/32)^2 := by
    apply le_trans _ (pow_le_pow_left₀ (mul_nonneg q.nonneg (by positivity)) hp 2)
    rw [mul_pow,mul_comm D]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg D]) (sq_nonneg _)
  have hr := q.classical n hx (q.band.full hx) hu
  have hg : GeometrySmall (low n) M E x (1/32) :=
    ⟨hr.annulus,by norm_num,(hd (q.off hs hx hu)).trans hh⟩
  obtain ⟨hv,hu'⟩ := hl (q.band.full hx) hr hg C
  have hy : L * faceCost n M E x ≤ L*A*e^2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha (q.sample hs hx).trial) hL
  exact ⟨hv.trans hy,fun t ht => (hu' t ht).trans hy⟩

end Vacuum.Geometry.Spin.Spherical.Launch
