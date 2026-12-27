module

public import Vacuum.Cap.PhysicalHodge
public import Vacuum.Geometry.RoundTiltIdentity
public import Vacuum.Geometry.RoundDriftSplit
public import Vacuum.Geometry.RaySource

/-! Unscaling the individual first-order comparison inputs.
All bounds come directly from geometrySum on the two normalized tiles. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set
open scoped Topology ComplexConjugate

variable {x : Vec} {M : Lorentz} {E : Tetrad} {n : ℕ} {ε : ℝ} {i : Slot}

def loss (x : Vec) := mag (-(1/3)) x
def bound (x : Vec) (ε : ℝ) := ε^2*loss x

theorem loss_pos (x : Vec) : 0 ≤ loss x := mag_nonneg _ _
theorem loss_large (h : Annular x) : 1 ≤ loss x := weak_large h.band
theorem bound_nonneg (x : Vec) (ε : ℝ) : 0 ≤ bound x ε :=
  mul_nonneg (sq_nonneg _) (loss_pos _)

theorem radius_bounds (h : Annular x) :
    normSq (rho x) ≤ 4 ∧ x 0 ^ 2 ≤ 4 ∧ radius x ^ 2 ≤ 16 := by
  have hu := (div_le_iff₀ h.inside.2).mp (abs_le.mp h.band.magnitude).2
  have hl := (le_div_iff₀ h.inside.2).mp (abs_le.mp h.band.magnitude).1
  have hh : 1 ≤ x 1 ^ 2 := by nlinarith [h.scale.1]
  have ht := h.radius_bound
  rw [mul_pow] at ht
  refine ⟨?_,?_,?_⟩
  · rw [rho,normSq_ofReal]
    have hs := mul_le_mul_of_nonneg_right hh (sq_nonneg (polar x).ρ)
    nlinarith only [hs,ht]
  · nlinarith [h.scale.2,h.scale.1]
  · unfold radius
    nlinarith [h.scale.2,h.scale.1]

theorem radius_slope (h : Annular x) : normSq (du 0 rho x) ≤ 64 := by
  have hu := (radius_bounds h).2.1
  have hh : normSq (rho x)^2 ≤ 16 := by
    nlinarith [(radius_bounds h).1,normSq_nonneg (rho x)]
  simp [du,rho_derivative h.inside.1,conormal,normSq_mul,map_pow,normSq_ofReal]
  nlinarith only [mul_le_mul hh hu (sq_nonneg (x 0)) (by norm_num)]

theorem radius_angle (h : Annular x) (hi : Horizontal i) : du i rho x = 0 := by
  rcases hi with rfl|rfl <;> simp [du,rho_derivative h.inside.1,conormal]

structure SmallFields (M : Lorentz) (E : Tetrad) (n : ℕ) (x : Vec) (ε : ℝ) : Prop where
  chart : ClassicalAt M E n x
  order : 1 ≤ n
  small : GeometrySmall n M E x ε
  size : ε ≤ 1

variable {j : Entry} {f : Scalar}

theorem loose_entry (h : Annular x) (j : Entry) :
    mag (-(j.exponent+j.exponent)) x ≤ loss x :=
  mag_anti h (by cases j <;> norm_num [Entry.exponent])

theorem unscale {z : ℂ} (h : Annular x)
    (hz : normSq (Calc.radial j.exponent x*z) ≤ ε^2) :
    normSq z ≤ bound x ε := by
  rw [normSq_mul,Calc.radial,normSq_ofReal,← mag_add h] at hz
  have hu := mul_le_mul_of_nonneg_right hz (mag_nonneg (-(j.exponent+j.exponent)) x)
  rw [mul_comm (mag _ x),mul_assoc,← mag_add h,add_neg_cancel,mag_zero,mul_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (loose_entry h j) (sq_nonneg ε))

theorem SmallFields.value (h : SmallFields M E n x ε) (j : Entry) :
    normSq (connectionField M E j x) ≤ bound x ε :=
  unscale (j:=j) h.chart.annulus ((sumSq_ge (I:=[]) (n:=n) (Nat.zero_le _)
    (scaledField M E j) x).trans ((geometrySum_ge _ _ _ _ _).trans h.small.bound))

theorem SmallFields.diff (h : SmallFields M E n x ε) (j : Entry) :
    DifferentiableAt ℝ (connectionField M E j) x :=
  (h.chart.entry_reg j).differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt h.order)

theorem SmallFields.jet (h : SmallFields M E n x ε) (j : Entry) {i : Slot}
    (hi : i = 0 ∨ Horizontal i) :
    normSq (du i (connectionField M E j) x) ≤ 4*bound x ε := by
  have hr := (radial_reg (n:=1) j.exponent h.chart.inside h.chart.off).differentiableAt one_ne_zero
  have hu := (sumSq_ge (I:=[i]) (n:=n) h.order (scaledField M E j) x).trans
    ((geometrySum_ge _ _ _ _ _).trans h.small.bound)
  let c := connectionField M E j
  let w := radialFactor j.exponent i x
  have ha : normSq w ≤ 1 := by
    rcases hi with rfl|rfl|rfl <;> cases j <;>
      norm_num [w,radialFactor,Entry.exponent,normSq_ofReal]
  have he : du i (scaledField M E j) x = Calc.radial j.exponent x * (du i c x + w*c x) := by
    unfold du c w scaledField
    rw [D_product hr (h.diff j),show D (conormal i x) (Calc.radial j.exponent) x =
      _ from radial_step _ _ h.chart.inside h.chart.off]
    ring
  simp only [iter] at hu
  rw [he] at hu
  have hv := unscale (j:=j) h.chart.annulus hu
  have hw : normSq (w*c x) ≤ bound x ε := by
    rw [normSq_mul]
    exact (mul_le_of_le_one_left (normSq_nonneg _) ha).trans (h.value j)
  have hs := norm_sub (du i c x + w*c x) (w*c x)
  rw [add_sub_cancel_right] at hs
  change normSq (du i c x) ≤ _
  linarith only [hv,hw,hs]

end Vacuum.Cap.Comparison
