module

public import Vacuum.Geometry.MovingEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The affine weight 1+q(v-1) on a doubled interval has endpoint
gain 1+q. It can be used repeatedly after division by that gain.
Its divergence cost is absorbed by the physical density. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

variable {M N : Lorentz} {E F : Tetrad} {a b q : ℝ} {n : ℕ}
  {C : Cutoff} {x : Vec} {X : Vec → Vec}

def gain (C : Cutoff) (q : ℝ) := 0 ≤ q ∧ q ≤ C.μ/4096

def slopeWeight (q : ℝ) (v : ℝ) := 1 + q*(v-1)

def scaledCurrent (q : ℝ) (X : Vec → Vec) (x : Vec) := slopeWeight q (x 1) • X x

theorem gain.range (h : gain C q) {t : ℝ} (ht : t ∈ doubled) :
    slopeWeight q t ∈ Icc (1:ℝ) 2 := by
  have he : t-1 ≤ 1 := by linarith only [ht.2]
  have hh : q ≤ 1 := by linarith only [h.2,C.size.2]
  exact ⟨le_add_of_nonneg_right (mul_nonneg h.1 (sub_nonneg.mpr ht.1)),
    by unfold slopeWeight; linarith only [mul_le_mul_of_nonneg_left he h.1,hh]⟩

theorem slopeWeight_diff (q : ℝ) : Differentiable ℝ (fun x : Vec => slopeWeight q (x 1)) := by
  unfold slopeWeight
  fun_prop

theorem slopeWeight_D (q : ℝ) (a x : Vec) :
    D a (fun y : Vec => slopeWeight q (y 1)) x = q * a 1 := by
  unfold slopeWeight
  have hd : DifferentiableAt ℝ (fun y : Vec => y 1) x := (coord 1).differentiableAt
  have he := hd.fun_sub (differentiableAt_const (1:ℝ))
  have hu : D a (fun y : Vec => q*(y 1-1)) x = q*D a (fun y : Vec => y 1-1) x := by
    rw [D,fderiv_const_mul he]
    rfl
  rw [D_add a (differentiableAt_const 1) ((differentiableAt_const q).fun_mul he),
    hu,D_sub a hd (differentiableAt_const 1),D_coord]
  simp

theorem weighted_div (M : Lorentz) (q : ℝ) (h : DifferentiableAt ℝ X x) :
    M.divergence (scaledCurrent q X) x =
      slopeWeight q (x 1)*M.divergence X x + q * X x 1 :=
  (M.div_weight (slopeWeight_diff q x) h).trans (by rw [slopeWeight_D])

theorem density_v (h : ClassicalAt M E n x) :
    0 ≤ hierarchyDensity n M E x ∧
    ∀ C : Cutoff, hierarchy n C M E x 1 ≤ x 1 * (4 * hierarchyDensity n M E x) := by
  have hc := h.chart h.off
  have hv : 0 ≤ vHierarchy n M E x :=
    Finset.sum_nonneg fun _ _ => vDensity_nonneg ..
  have hd : vHierarchy n M E x ≤ hierarchyDensity n M E x := by
    apply Finset.sum_le_sum
    intro I _
    let Y := curvatureWord (modes I) M E x
    change vDensity (x 0/x 1) Y ≤ Shell.density (x 0/x 1) Y
    unfold vDensity Shell.density
    have he := le_mul_of_one_le_left
      (add_nonneg (add_nonneg (Complex.normSq_nonneg (Y 2)) (Complex.normSq_nonneg (Y 3)))
      (Complex.normSq_nonneg (Y 4))) (show 1 ≤ singular (x 0/x 1) from hc.band.strong)
    linarith only [he,Complex.normSq_nonneg (Y 4)]
  exact ⟨hv.trans hd,fun C => (hierarchical_v hc C n).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by norm_num)) hc.positive.le)⟩

theorem weighted_point {A : ℝ} (h : ClassicalAt M E n x) (ht : x 1 ≤ 2)
    (hp : 0 ≤ A) (hg : gain C q)
    (he : M.divergence (hierarchy n C M E) x + C.μ/256 * hierarchyDensity n M E x ≤ A) :
    M.divergence (scaledCurrent q (hierarchy n C M E)) x +
      C.μ/512 * hierarchyDensity n M E x ≤ 2*A := by
  have hw := hg.range (show x 1 ∈ doubled from ⟨h.scale,ht⟩)
  have h₀ := (density_v h).1
  have hv : hierarchy n C M E x 1 ≤ 8*hierarchyDensity n M E x :=
    ((density_v h).2 C).trans ((mul_le_mul_of_nonneg_right ht
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h₀)).trans_eq (by ring))
  have hh := (mul_le_mul_of_nonneg_left he (zero_le_one.trans hw.1)).trans
    (mul_le_mul_of_nonneg_right hw.2 hp)
  have hf := (mul_le_mul_of_nonneg_left hv hg.1).trans
    (mul_le_mul_of_nonneg_right hg.2 (mul_nonneg (by norm_num) h₀))
  have h₁ := mul_le_mul_of_nonneg_right hw.1 (mul_nonneg C.size.1.le h₀)
  rw [weighted_div M q (h.hierarchy_diff C)]
  linarith only [hh,hf,h₁]

end Vacuum.Geometry.Spin.Spherical.Launch
