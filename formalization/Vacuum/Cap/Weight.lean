module

public import Vacuum.Cap.Truncation

/-!
The overlap cutoff and the power of the scale. In q=(1-s)/(1+s),
the cutoff varies between q=.68 and q=.69. We keep its derivative
as a genuine current density in the overlap.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory
open scoped Topology

def blend (s : ℝ) := Real.smoothTransition ((4/21-s)/(4/21-31/169))

theorem blend_range (s : ℝ) : blend s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem blend_one {s : ℝ} (hs : s ≤ 31/169) : blend s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4/21-31/169)]
  linarith only [hs]

theorem blend_zero {s : ℝ} (hs : 4/21 ≤ s) : blend s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by norm_num))

theorem change_clock (x : Vec) : changeChart x 0 = x 0 ∧ changeChart x 1 = x 1 :=
  ⟨add_zero (x 0),add_zero (x 1)⟩

def divider : Multiplier where
  val x := blend (x 0/x 1)
  regular x hx _ := by
    have hv : x 1 ≠ 0 := hx.2.ne'
    apply (Real.smoothTransition.contDiff (n:=1)).contDiffAt.comp
    fun_prop (disch := norm_num [hv])
  transfer x := by rw [(change_clock x).1,(change_clock x).2]
  range x _ := ⟨(blend_range _).1,(blend_range _).2.trans (by norm_num)⟩

variable {σ : ℝ} {x : Vec}

def power (σ : ℝ) (x : Vec) := x 1 ^ σ

theorem power_reg (σ : ℝ) (hv : 0 < x 1) : ContDiffAt ℝ 1 (power σ) x :=
  (Real.contDiffAt_rpow_const (n:=1) (p:=σ) (Or.inl hv.ne')).comp x (coord 1).contDiff.contDiffAt

def scaled (hs : σ ∈ Ioc 0 1) : Multiplier where
  val x := power σ x * divider.val x
  regular x hx hu := (power_reg σ hx.2).mul (divider.regular x hx hu)
  transfer x := by rw [divider.transfer,power,power,(change_clock x).2]
  range x hx := by
    have hp := zero_lt_one.trans_le hx.scale.1
    have hm : power σ x ≤ 2 := by
      apply (Real.rpow_le_rpow_of_exponent_le hx.scale.1 hs.2).trans
      rw [Real.rpow_one]
      exact hx.scale.2
    have hh := blend_range (x 0/x 1)
    exact ⟨mul_nonneg (Real.rpow_nonneg hp.le _) hh.1,
      (mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) hh.2).trans hm⟩

theorem scaled_zero (hs : σ ∈ Ioc 0 1) (he : x 0/x 1 = 1/5) : (scaled hs).val x = 0 := by
  simp only [scaled,divider,he,blend_zero (show (4:ℝ)/21 ≤ 1/5 by norm_num),mul_zero]

theorem power_deriv (σ : ℝ) (hv : 0 < x 1) (u : Vec) :
    D u (power σ) x = σ * (x 1 ^ σ / x 1) * u 1 := by
  have hd := Real.hasDerivAt_rpow_const (x:=x 1) (p:=σ) (Or.inl hv.ne')
  change D u ((fun r : ℝ => r ^ σ) ∘ (coord 1)) x = _
  rw [D_comp u hd.differentiableAt ((coord 1).differentiableAt)]
  change D (D u (fun y => y 1) x) (fun r : ℝ => r ^ σ) (x 1) = _
  rw [D_coord,D,hd.hasFDerivAt.fderiv,Real.rpow_sub_one hv.ne']
  simp [mul_comm]

theorem divider_fixed (hv : 0 < x 1) (he : x 0/x 1 < 31/169) (u : Vec) :
    D u divider.val x = 0 := by
  have hh : ContinuousAt (fun y : Vec => y 0/y 1) x :=
    (continuous_apply 0).continuousAt.div (continuous_apply 1).continuousAt hv.ne'
  have hu : divider.val =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
    (hh.eventually (gt_mem_nhds he)).mono fun y hy => blend_one (le_of_lt hy)
  rw [D_congr hu,D_const]

namespace Face

def overlap (P : Face) (C : Cutoff) (σ : ℝ) (x : Vec) :=
  power σ x * P.correctionFlux C divider x

variable {P : Face}

theorem overlap_off (P : Face) (C : Cutoff) (σ : ℝ)
    (hv : 0 < x 1) (he : x 0/x 1 < 31/169) :
    P.overlap C σ x = 0 := by
  rw [overlap,correctionFlux,divider_fixed hv he,mul_zero]

theorem scale_cost (h : NormalizedAt P.M P.E x) (ha : Annular x) (C : Cutoff)
    (hs : σ ∈ Ioc 0 1) :
    P.correctionFlux C (scaled hs) x ≤
      (4*σ)*P.weightedMass (scaled hs) x + P.overlap C σ x := by
  have hv := ha.inside.2
  have hp := (power_reg σ hv).differentiableAt one_ne_zero
  have hc := (divider.regular x ha.inside ha.off).differentiableAt one_ne_zero
  rw [correctionFlux,show (scaled hs).val = fun y => power σ y * divider.val y from rfl,
    D_product hp hc,power_deriv σ hv]
  apply add_le_add_left
  have hk := (scale_zero (P:=P) h ha.off C).2
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk
      (mul_nonneg hs.1.le (div_nonneg (Real.rpow_nonneg hv.le _) hv.le)))
    (divider.range x ha).1).trans
  change _ ≤ 4*σ * (x 1 ^ σ * divider.val x * P.curvature x)
  apply le_of_eq
  field_simp

end Face

end Vacuum.Cap.Comparison
