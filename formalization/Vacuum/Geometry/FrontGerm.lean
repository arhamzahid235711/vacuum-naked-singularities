module

public import Vacuum.Geometry.FrontPiece
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reduction of the angular derivative of |shear|² to the available
angular shear trace. No ordinary incoming derivative of an optical
coefficient is charged at the shifted origin. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

def shearPart (i : Slot) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  2 * (du i (shear M E) x * conj (shear M E x) +
    shear M E x * conj (du i (shear M E) x))

def angularLoad (M : Lorentz) (E : Tetrad) (x : Vec) :=
  screenCoord E 2 x * shearPart 2 M E x + screenCoord E 3 x * shearPart 3 M E x

def load (M : Lorentz) (E : Tetrad) (x : Vec) :=
  let t := 2*(expansion M E x + reciprocal x)
  (lapse M E x - 3*expansion M E x - I*turnRate M E x) * gradient M E x -
    shear M E x * conj (gradient M E x) - angularLoad M E x -
    t * (shear M E x * conj (boostPair M E x)) - 2 * (shearNorm M E x * boostPair M E x) -
    t * conj (W M E x 3)

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {v : ℝ} {z : Point}

theorem shear_part (h : OpticalAt M E x) {i : Slot} (hi : Horizontal i) :
    shearPart i M E x = ↑(D (axis i) (shearSquare M E) x) := by
  have hd : DifferentiableAt ℝ (shear M E) x := h.shear_diff _
  have hh : (fun y => (↑(shearSquare M E y) : ℂ)) = fun y => 2 * shearNorm M E y :=
    funext (shear_square M E)
  have ht := hd.fun_mul (cnj_diff hd)
  rw [← D_ofReal h.shearSquare_diff,hh]
  unfold shearNorm
  rw [D_product (differentiableAt_const _) ht,D_product hd (cnj_diff hd),D_cnj hd,D_const]
  have he : conormal i x = axis i := by rcases hi with rfl|rfl <;> simp [conormal]
  rw [shearPart,du,he,zero_mul,zero_add]

theorem screen_on_front {i : Slot} (h : FrontAt M E x) (hi : Horizontal i)
    (ht : E i x 1 = 0) (f : Vec → ℝ) :
    D (E i x) f x = E i x 2 * D (axis 2) f x + E i x 3 * D (axis 3) f x := by
  have hu := h.tangent (i:=i) (by rcases hi with rfl|rfl <;> decide)
  have hh : E i x = E i x 2 • axis 2 + E i x 3 • axis 3 := by
    ext j; fin_cases j <;> simp [axis,hu,ht]
  conv_lhs => rw [hh]
  simp [D]

theorem angular_load (h : FrontAt M E x) (ht : E 2 x 1 = 0) (hu : E 3 x 1 = 0) :
    angularLoad M E x = shearGradient M E x := by
  rw [angularLoad,shear_part h.toOpticalAt (.inl rfl),shear_part h.toOpticalAt (.inr rfl),
    shearGradient,screen_on_front h (.inl rfl) ht,screen_on_front h (.inr rfl) hu]
  apply Complex.ext <;> simp [screenCoord,mul_re,mul_im]

theorem Piece.regular_near (q : Piece n) (hv : v ∈ doubled) (hz : z ∈ disk) :
    ∀ᶠ y in 𝓝 (place 0 v z), y 0 = 0 → FrontAt q.M q.E y ∧ Reserve q.M q.E (n+1) y ∧
      q.E 1 y 1 = 1 ∧ q.E 2 y 1 = 0 ∧ q.E 3 y 1 = 0 := by
  have hm := q.band.front hv hz
  have ht := q.gauge.front _ hm rfl
  filter_upwards [ht.front_near,(q.gauge.regular _ hv z).germ,
    (q.gauge.ray.chart _ hm).dual] with y hy hh hd h₀
  have he (i : Slot) := (hd (q.E i y)).symm.trans (hh.here.gram 0 i)
  have h₁ := he 1
  have h₂ := he 2
  have h₃ := he 3
  simp [normalGram] at h₁ h₂ h₃
  exact ⟨hy h₀,hh,by linarith,by linarith,by linarith⟩

theorem Piece.load_identity (q : Piece n) (hv : v ∈ doubled) (hz : z ∈ disk) :
    ∀ᶠ y in 𝓝 (place 0 v z), y 0 = 0 →
      load q.M q.E y = reduced 2 q.E (gradient q.M q.E) y := by
  filter_upwards [q.regular_near hv hz] with y hh h₀
  obtain ⟨h,r,h₁,h₂,h₃⟩ := hh h₀
  have hm := r.metric.of_le (Nat.cast_le.mpr (show 3 ≤ n+1+3 by omega))
  have he (i : Slot) := (r.tetrad i).of_le (Nat.cast_le.mpr (show 3 ≤ n+1+2 by omega))
  simp only [Nat.cast_ofNat] at hm he
  rw [gradient_equation h q.gauge.ray.vacuum h₁ hm he,load,gradientSource,
    angular_load h h₂ h₃,mul_assoc 2 (shearNorm _ _ _)]

end Vacuum.Geometry.Spin.Spherical.Round.Front
