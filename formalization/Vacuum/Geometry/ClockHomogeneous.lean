module

public import Vacuum.Geometry.NegativeCurrent
public import Vacuum.Geometry.FrontPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Homogeneity of the actual lifted commutation fields under a
change of optical scale. One cannot obtain the required flux scaling
by multiplying by unspecified equivalence constants at each seam. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell Complex
open scoped Topology

variable {M N : Lorentz} {E F : Tetrad} {r : ℝ} {n : ℕ}
  {x : Vec} {w : RayLabels}

@[simp] theorem doubled_u (r : ℝ) (x : Vec) : Front.dilate r x 0 = r*x 0 := rfl
@[simp] theorem doubled_v (r : ℝ) (x : Vec) : Front.dilate r x 1 = r*x 1 := rfl
@[simp] theorem doubled_two (r : ℝ) (x : Vec) : Front.dilate r x 2 = x 2 := rfl
@[simp] theorem doubled_three (r : ℝ) (x : Vec) : Front.dilate r x 3 = x 3 := rfl

theorem mode_slope (hr : r ≠ 0) (x : Vec) :
    Spherical.slope (Front.dilate r x) = Spherical.slope x := by
  simp only [Spherical.slope,radius,doubled_u,doubled_v,← mul_add,← mul_sub,
    mul_div_mul_left _ _ hr]

theorem mode_vector (hr : r ≠ 0) (m : Mode) (x : Vec) :
    Front.dilate r (m.generator.Z x) = m.generator.Z (Front.dilate r x) := by
  funext i
  fin_cases i <;> simp [Mode.generator,Mode.vector,mode_slope hr,Direction.harmonic,
    Direction.grad₁,Direction.grad₂,Direction.numerator,factor,mul_assoc]

theorem mode_matrix (hr : r ≠ 0) (m : Mode) (x : Vec) :
    m.generator.A (Front.dilate r x) = m.generator.A x := by
  have he : radius (Front.dilate r x) = r * radius x := by
    simp [radius,mul_sub]
  have ht (p : ℝ) {i : Slot} (h : i = 0 ∨ i = 1) :
      p * Front.dilate r x i = r * (p*x i) := by rcases h with rfl|rfl <;> simp [mul_left_comm]
  change (m.spin _).matrix = (m.spin _).matrix
  congr 1
  simp only [Mode.spin,mode_slope hr,ht _ (.inl rfl),ht _ (.inr rfl),he,mul_assoc,
    Direction.harmonic,Direction.grad₁,Direction.grad₂,Direction.numerator,Direction.twist,
    doubled_two,doubled_three,factor,mul_div_mul_left _ _ hr]

theorem scale_read (R : Tensor) (r : ℝ) : read (r • R) = r • read R := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [read,blade,real_smul] <;> ring

theorem scale_W (h : ScaleMatch r M N E F (Front.dilate r) x) :
    W M E x = (r^2) • W N F (Front.dilate r x) := by
  have he : components M E x = (r^2) • components N F (Front.dilate r x) := by
    funext i j k l
    exact h.curvature (Front.dilate r).contDiff.contDiffAt i j k l
  rw [W,W,he,scale_read]

theorem scale_word (J : List Mode) (h : ScaleMatch r M N E F (Front.dilate r) x)
    (hn : Reserve N F J.length (Front.dilate r x)) :
    curvatureWord J M E x = (r^2) • curvatureWord J N F (Front.dilate r x) := by
  induction J generalizing x with
  | nil => exact scale_W h
  | cons m J ih =>
    let Φ := Front.dilate r
    let Y := curvatureWord J N F
    have hs : Reserve N F J.length (Φ x) := hn.weaken (by simp)
    have ht : curvatureWord J M E =ᶠ[𝓝 x] fun y => r^2 • (Y ∘ Φ) y := by
      filter_upwards [h.germ,Φ.continuous.continuousAt.eventually hs.germ] with y hy hy'
      exact ih hy hy'
    have hd := hs.curvature.differentiableAt one_ne_zero
    have hd' := hd.comp x Φ.differentiableAt
    have hv : D (m.generator.Z x) Φ x = m.generator.Z (Φ x) := by
      rw [D,ContinuousLinearMap.fderiv]
      exact mode_vector h.positive.ne' _ _
    change m.generator.lift (curvatureWord J M E) x = r^2 • m.generator.lift Y (Φ x)
    rw [Lie.Generator.lift,Lie.Generator.lift,D_congr ht,ht.self_of_nhds,
      D_smul _ (differentiableAt_const (r^2)) hd',D_const,zero_smul,add_zero,
      D_comp _ hd Φ.differentiableAt,hv,Lie.action_right_smul,smul_add]
    rw [show m.generator.A (Φ x) = m.generator.A x from mode_matrix h.positive.ne' _ _]
    rfl

theorem scale_vflux (r : ℝ) (k : Weights) (Y : Pack) :
    vFlux k ((r^2) • Y) = r^4 * vFlux k Y := by
  simp only [vFlux,Finset.mul_sum,Pi.smul_apply,real_smul,normSq_mul,normSq_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem scale_wordClock (J : List Mode) (h : ScaleMatch r M N E F (Front.dilate r) x)
    (hm : NormalizedAt M E x) (hn : NormalizedAt N F (Front.dilate r x))
    (ht : Reserve N F J.length (Front.dilate r x)) (C : Cutoff) :
    wordCurrent J C M E x 1 = r^3 * wordCurrent J C N F (Front.dilate r x) 1 := by
  have he {M E y} (h : NormalizedAt M E y) :
      wordCurrent J C M E y 1 =
      y 1 * (H (y 0/y 1) * vFlux (C.k (y 0/y 1)) (curvatureWord J M E y)) := by
    have hg (u : Vec) : M.g y (E 0 y) u = -2 * D u (coord 1) y := by
      simpa [D] using h.dual.self_of_nhds u
    have ha := h.here.vFlux hg (C.weights (coord 0) (coord 1)) (curvatureWord J M E)
      (correctionWord J M E)
    rw [C.vFlux_scale] at ha
    rw [D,ContinuousLinearMap.fderiv] at ha
    exact ha
  rw [he hm,he hn,scale_word J h ht,scale_vflux,doubled_u,doubled_v,
    mul_div_mul_left _ _ h.positive.ne']
  ring

theorem scale_clock (h : ScaleMatch r M N E F (Front.dilate r) x)
    (hm : NormalizedAt M E x) (hn : NormalizedAt N F (Front.dilate r x))
    (ht : Reserve N F n (Front.dilate r x)) (C : Cutoff) :
    hierarchy n C M E x 1 = r^3 * hierarchy n C N F (Front.dilate r x) 1 := by
  rw [hierarchy,hierarchy,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hi => scale_wordClock _ h hm hn (ht.weaken (modes_le hi)) C

end Vacuum.Geometry.Spin.Spherical.Launch
