module

public import Vacuum.Geometry.CollarCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the outer ratio cut the physical face density is bounded by
a continuous majorant with integral O(η²+B⁴). Here η is the cost
of the raw geodesic collar and B is the bootstrap size. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
  {n : ℕ} {a b e B η : ℝ} {x : Vec}

theorem outer_cut (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M E f z a b e B η}, StepBudget n M E f z (RatioBand.strip a b) e B →
      SignedBand a b → Outer n M E f z a η → η ≤ 1 →
      cutMass a (major n M E) ≤ A * (η^2+B^4) := by
  obtain ⟨A,hA,ha⟩ := outer_price hn
  obtain ⟨D,hD,hd⟩ := corrected_cut n
  let V := volume.real chartLabels
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨A*(V+5)+2*D,by positivity,?_⟩
  intro M E f z a b e B η h hs ho he
  have ht := left_mem_Icc.mpr hs.strict.le
  have hh := h.tilt_mixed hs.reaches (by norm_num)
  have hp : cutMass a (tiltSize n f z) ≤ 5*B^2 := by
    exact (attained_cut hs.strict ht (fun _ hx => (h.tilted _ hx).continuous) hh).trans_eq
      (by norm_num)
  have hi := cut_finite ht (square_cont h.toSmoothPiece)
  have hj := cut_finite ht (show ContinuousOn (tiltSize n f z) _ from
    fun _ hx => (h.tilted _ hx).continuous.continuousWithinAt)
  have hc := cut_finite ht (show ContinuousOn (corrected n M E) _ from
    fun _ hx => (corrected_cont (h.reserve hx)).continuousWithinAt)
  have hu : cutMass a (squareSum n M E) ≤ A*(V+5)*η^2 := by
    have hr : IntegrableOn (fun _ => (1:ℝ)) chartLabels :=
      integrableOn_const labels_compact.measure_lt_top.ne
    apply (integral_mono_ae hi (((hr.fun_add hj).const_mul (η^2)).const_mul A)
      ((ae_restrict_mem labels_compact.measurableSet).mono (ha h hs ho he))).trans
    rw [integral_const_mul,integral_const_mul,integral_add hr hj,setIntegral_const,smul_eq_mul,
      mul_one,mul_right_comm A,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right (hp.trans (by linarith [h.small] : 5*B^2 ≤ 5)) _) (sq_nonneg _)) hA
  have hu' := hd h hs a ht
  unfold cutMass major
  erw [integral_add hi (hc.const_mul 2),integral_const_mul]
  apply (add_le_add hu (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 2))).trans
  have h₁ : 0 ≤ A*(V+5)*B^4 := by positivity
  have h₂ : 0 ≤ 2*D*η^2 := by positivity
  linarith only [h₁,h₂]

theorem classical (h : RayBudget n M E (RatioBand.strip a b) e B) (hs : SignedBand a b)
    (x : Vec) (hx : x ∈ RatioBand.strip a b) (hu : x 0 ≠ 0) : ClassicalAt M E n x :=
  ⟨h.chart _ hx,RatioBand.annulus (hs.full hx) hu,h.vacuum,h.high _ hx,
    h.frame_high _ hx,h.fixed _ hx⟩

theorem small_geometry (hn : 6 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {M E a b e B}, RayBudget n M E (RatioBand.strip a b) e B →
      SignedBand a b → 0 ≤ B → B ≤ δ →
      ∀ x ∈ RatioBand.strip a b, x 0 ≠ 0 → GeometrySmall (low n) M E x (1/32) := by
  let T := geometryCost (low n)
  have ht : 0 ≤ T := geometryCost_nonneg _
  refine ⟨(1/32)/(1+T),by positivity,?_⟩
  intro M E a b e B h hs hB hb x hx hu
  have hk : low n + 3 ≤ n := by unfold low; omega
  have hh := geometry_sobolev (classical h hs) h.geom hs.strict hk hx hu
  have hp := (le_div_iff₀ (by positivity : 0 < 1+T)).mp hb
  refine ⟨RatioBand.annulus (hs.full hx) hu,by norm_num,hh.trans ?_⟩
  apply le_trans _ (pow_le_pow_left₀ (mul_nonneg hB (by positivity)) hp 2)
  rw [mul_pow,mul_comm (geometryCost _)]
  exact mul_le_mul_of_nonneg_left (show T ≤ (1+T)^2 by nlinarith [sq_nonneg T]) (sq_nonneg _)

theorem outer_point (hn : 6 ≤ n) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧ ∀ {M E a b e B},
      RayBudget n M E (RatioBand.strip a b) e B → SignedBand a b → 0 ≤ B → B ≤ δ →
      ∀ x ∈ RatioBand.strip a b, x 0/x 1 = a → ∀ C : Cutoff,
      M.volumeDensity x * sloped a (hierarchy n C M E x) ≤ D * major n M E x := by
  obtain ⟨δ,hδ,hd⟩ := small_geometry hn
  obtain ⟨D,hD,hp⟩ := boundary_upper n
  refine ⟨δ,D,hδ,hD,?_⟩
  intro M E a b e B h hs hB hb x hx hr C
  have ht := hr.le.trans hs.outer
  have hu : x 0 ≠ 0 := by
    intro hz
    rw [hz,zero_div] at ht
    norm_num at ht
  have h₀ := classical h hs x hx hu
  have ht' := (hp (hs.full hx) h₀ (hd h hs hB hb x hx hu) C).2 a
    ⟨hs.first,hs.strict.le.trans hs.last⟩
  exact (mul_le_mul_of_nonneg_left (le_abs_self _)
    (M.volume_pos h₀.here.inside).le).trans (ht'.trans
      (mul_le_mul_of_nonneg_left (major_dominates _ _ _ h₀.annulus ht) hD))

end Vacuum.Geometry.Spin.Spherical.Launch
