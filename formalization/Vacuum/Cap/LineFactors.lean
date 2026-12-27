module

public import Vacuum.Cap.LineIntegrals

/-! The integrating factors for trace, screen and boost are uniformly
invertible on all normalized comparison intervals. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Spherical Calc Round Filter Set Complex
open scoped Topology

variable {x : Vec} {f : Scalar}

theorem radial_square (hx : Annular x) :
    normSq (radialOne x) ≤ 16 ∧ 1 ≤ 4*normSq (radialOne x) := by
  have hp := congrArg normSq (radial_cancel hx.inside)
  rw [normSq_mul,map_one] at hp
  have hm := mul_le_mul_of_nonneg_right (radius_bounds hx).1 (normSq_nonneg (radialOne x))
  exact ⟨by rw [radialOne,normSq_ofReal,← sq]; exact (radius_bounds hx).2.2,
    by linarith only [hp,hm]⟩

structure Factor (k : ℂ) (w : Scalar) : Prop where
  smooth : ∀ y, ContDiffAt ℝ 1 w y
  upper : ∀ {y}, Annular y → normSq (w y) ≤ 256
  lower : ∀ {y}, Annular y → 1 ≤ 16*normSq (w y)
  law : ∀ {y f}, Annular y → DifferentiableAt ℝ f y →
    normal (fun z => w z * f z) y = w y * rate k f y

theorem first_factor : Factor 1 radialOne := by
  constructor
  · exact fun y => ofRealCLM.contDiff.contDiffAt.comp _
      (show ContDiffAt ℝ 1 radius y by unfold radius; fun_prop)
  · intro y hy
    exact (radial_square hy).1.trans (by norm_num)
  · intro y hy
    linarith only [(radial_square hy).2]
  · intro y f hy hf
    simpa only [rate,one_mul] using radial_once hy.inside hf

theorem second_factor : Factor 2 radialTwo := by
  constructor
  · exact fun y => (first_factor.smooth y).mul (first_factor.smooth y)
  · intro y hy
    rw [radialTwo,normSq_mul]
    nlinarith [(radial_square hy).1,normSq_nonneg (radialOne y)]
  · intro y hy
    rw [radialTwo,normSq_mul]
    nlinarith [(radial_square hy).2]
  · exact fun {_ _} hy hf => radial_twice hy.inside hf

namespace Line

variable {L : Line} {U : Vec → ℝ} {t c : ℝ} {k : ℂ} {w : Scalar}

theorem regular.multiply (hf : L.regular f) (hw : Factor k w) :
    L.regular (fun y => w y*f y) :=
  fun u hu => (hw.smooth _).mul (hf u hu)

theorem zeroTrace.multiply (hf : L.zeroTrace f) (hw : Factor k w) :
    L.zeroTrace (fun y => w y*f y) := by
  have hc := ((hw.smooth _).continuousAt.comp
    (L.point_continuous.continuousAt (x:=0))).continuousWithinAt (s:=Ioi 0)
  simpa only [zeroTrace,mul_zero,Function.comp_def] using (show Tendsto (fun s => w (L.point s) * f (L.point s))
    (𝓝[>] 0) (𝓝 (w (L.point 0) * 0)) from Tendsto.mul hc hf)

theorem remove_factor (hw : Factor k w) (ht : t ∈ L.ray) (f : Scalar) :
    normSq (f (L.point t)) ≤ 16*normSq (w (L.point t) * f (L.point t)) := by
  rw [normSq_mul,← mul_assoc]
  exact le_mul_of_one_le_left (normSq_nonneg _) (hw.lower (L.annular ht))

theorem Cost.solve (h : L.Cost U) (hw : Factor k w) (hf : L.regular f) (hz : L.zeroTrace f)
    (hc : 0 ≤ c) (he : ∀ s ∈ L.ray,
      normSq (rate k f (L.point s)) ≤ c * (loss (L.point s) * U (L.point s)))
    (ht : t ∈ L.ray) :
    normSq (f (L.point t)) ≤ 16384*c * L.integrate U := by
  have hm (s : ℝ) (hs : s ∈ L.ray) :
      normSq (normal (fun y => w y * f y) (L.point s)) ≤
        (256*c)*(loss (L.point s)*U (L.point s)) := by
    rw [hw.law (L.annular hs) ((hf s hs).differentiableAt one_ne_zero),normSq_mul,mul_assoc 256]
    exact mul_le_mul (hw.upper (L.annular hs)) (he _ hs) (normSq_nonneg _) (by norm_num)
  have hb := h.primitive (hf.multiply hw) (hz.multiply hw) (by positivity) hm ht
  linarith only [remove_factor hw ht f,hb]

theorem Cost.solve_plain (h : L.Cost U) (hw : Factor k w) (hf : L.regular f)
    (hz : L.zeroTrace f) (hc : 0 ≤ c) (he : ∀ s ∈ L.ray,
      normSq (rate k f (L.point s)) ≤ c * U (L.point s))
    (ht : t ∈ L.ray) :
    normSq (f (L.point t)) ≤ 16384*c * L.integrate U :=
  h.solve hw hf hz hc (fun s hs => (he s hs).trans
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (h.nonneg _ hs) (loss_large (L.annular hs))) hc)) ht

end Line
end Vacuum.Cap.Comparison
