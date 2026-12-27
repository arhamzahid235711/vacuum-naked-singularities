module

public import Vacuum.Geometry.PointScreen
public import Vacuum.Geometry.CurvatureSobolev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The pointwise Codazzi recovery in UE-002. A single conormal
derivative of the incoming shape suffices, including the transverse
term from a tilted physical screen. No bound on N W₀ is used.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Filter Set Shell
open scoped ComplexConjugate Topology

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem point_codazzi (h : OpticalAt M E x) (hv : M.IsVacuum) (hx : x ∈ patch) :
    mD E x (connectionField M E .Bbar) - mD E x rho +
      conj (boostPair M E x) * Bm M E x - boostPair M E x * connectionField M E .Bbar x +
      rho x * boostPair M E x - barMD E x (Bm M E) -
      2 * (screenSpin M E x * Bm M E x) = W M E x 1 := by
  have he : connectionField M E .Bbar =ᶠ[𝓝 x] fun y => shapeScalar M E 0 y + rho y :=
    h.optical_near.mono fun _ hy => eq_add_of_sub_eq (trace_entry hy).symm
  have hr := (rho_coeff x hx).differentiableAt (by simp)
  have hd : mD E x (connectionField M E .Bbar) =
      mD E x (shapeScalar M E 0) + mD E x rho := by
    rw [mD,D_congr he,D_congr he,D_add _ (h.scalar_diff 0) hr,
      D_add _ (h.scalar_diff 0) hr,mD,mD]
    ring
  have hu := h.shape_codazzi (a:=0) hv (.inl rfl)
  simp only [codazziLower,codazziW,orientation,ite_true,ofReal_one,shearN_eq,trace_entry h,
    horizontalDiv] at hu
  rw [hd]
  linear_combination -hu

theorem point_one (n : ℕ) :
    Control n (fun s : Site (n+1) => s.curvature 1) Site.deviationRate := by
  have ht := CoeffBound.shape_part (trace_control (n+1))
  have hb := CoeffBound.shape_part (shear_control (n+1))
  have hh := (CoeffBound.regular_part (boost_control (n+1))).less (Nat.le_succ n)
  have he := ((ht.point_md.sub (point_rho n)).add (hh.cnj.low_product
    (hb.less (Nat.le_succ n)))).sub (hh.low_product (ht.less (Nat.le_succ n)))
  have hv := (he.add (hh.shape.deviation.smooth rho_coeff)).sub hb.point_bar
  apply (hv.sub (hb.point_spin.factor 2)).congr
  intro s
  filter_upwards [s.fields.optical.optical_near,patch_open.eventually_mem s.fields.inside]
    with y hy hx
  exact point_codazzi hy s.fields.vacuum hx

/-- A uniform bound with four orders to spare in (9). -/
theorem one_estimate (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {M : Lorentz} {E : Tetrad} {a b A : ℝ},
      (∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 → ClassicalAt M E n y) →
      RatioBand.strip a b ⊆ RatioBand.full →
      Attains (RatioBand.strip a b) (geometrySum n M E) A → a < b → k+4 ≤ n →
      geometryCost (k+1)*A ≤ 1 →
      ∀ x ∈ RatioBand.strip a b, x 0 ≠ 0 →
      weightedSum k (1/3) (fun y => W M E y 1) x ≤ C*A := by
  obtain ⟨C,hC,he⟩ := (point_one k).estimate (RatioBand.compact (-1) (1/3)) RatioBand.included
  refine ⟨C*(2*geometryCost (k+1)),mul_nonneg hC
    (mul_nonneg (by norm_num) (geometryCost_nonneg _)),?_⟩
  intro n M E a b A hh hs h hab hk ha x hx hn
  have ht := geometry_sobolev hh h hab hk hx hn (k:=k+1)
  have hu : geometrySum (k+1) M E x ≤ 1 := ht.trans ha
  let s : Site (k+1) := ⟨M,E,x,(hh _ hx hn).weaken (by omega),
    (geometrySum_mono (low_le _) _ _ _).trans hu⟩
  apply (mul_le_mul_of_nonneg_left (he s (hs hx)) (mag_nonneg (1/3) x)).trans
  rw [mul_left_comm,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((s.weighted_deviation hu).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num))) hC

end Vacuum.Geometry.Spin.Spherical.Calc
