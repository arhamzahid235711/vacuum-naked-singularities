module

public import Vacuum.Geometry.ChartCurvature
public import Vacuum.Geometry.ShapeCodazzi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Actual spin transformation of both horizontal shapes under a chart
isometry. The two normalized null vectors match. The oriented
orthonormal screen undergoes a point-dependent rotation, without
any assumption of vanishing skew part of the outgoing shape.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Filter Complex
open scoped Topology

def rotated₁ (E : Tetrad) (x : Vec) (c : ℂ) := c.re • E 2 x - c.im • E 3 x

def rotated₂ (E : Tetrad) (x : Vec) (c : ℂ) := c.im • E 2 x + c.re • E 3 x

structure TransitionAt (M N : Lorentz) (E F : Tetrad) (Φ : Vec → Vec) (q : Vec → ℂ)
    (x : Vec) : Prop where
  isometry : M.IsometryAt N Φ x
  left : FrameAt M E x
  right : FrameAt N F (Φ x)
  normal : ∀ᶠ y in 𝓝 x, ∀ a, Normal a → F a (Φ y) = D (E a y) Φ y
  turn : ∀ᶠ y in 𝓝 x, normSq (q y) = 1 ∧
    F 2 (Φ y) = D (rotated₁ E y (q y)) Φ y ∧
    F 3 (Φ y) = D (rotated₂ E y (q y)) Φ y

namespace TransitionAt

variable {M N : Lorentz} {E F : Tetrad} {Φ : Vec → Vec} {q : Vec → ℂ} {x : Vec}
    {a : Slot} (h : TransitionAt M N E F Φ q x)
include h

theorem unit : normSq (q x) = 1 := h.turn.self_of_nhds.1

theorem entry (ha : Normal a) (j k : Slot) (u v : Vec)
    (hj : F j (Φ x) = D u Φ x) (hk : F k (Φ x) = D v Φ x) :
    rot N F j a k (Φ x) = M.g x (M.cov id u (E a) x) v := by
  change N.g (Φ x) (N.cov id (F j (Φ x)) (F a) (Φ x)) (F k (Φ x)) = _
  rw [hj,hk]
  exact h.isometry.push_pair u v (h.left.diff a) (h.right.diff a)
    (h.normal.mono fun _ hy => hy a ha)

theorem entries (ha : Normal a) :
    let c := (q x).re
    let s := (q x).im
    let A := rot M E 2 a 2 x
    let B := rot M E 2 a 3 x
    let C := rot M E 3 a 2 x
    let D := rot M E 3 a 3 x
    rot N F 2 a 2 (Φ x) = c*c*A - c*s*B - s*c*C + s*s*D ∧
    rot N F 2 a 3 (Φ x) = c*s*A + c*c*B - s*s*C - s*c*D ∧
    rot N F 3 a 2 (Φ x) = s*c*A - s*s*B + c*c*C - c*s*D ∧
    rot N F 3 a 3 (Φ x) = s*s*A + s*c*B + c*s*C + c*c*D := by
  obtain ⟨_,h₁,h₂⟩ := h.turn.self_of_nhds
  rw [h.entry ha 2 2 _ _ h₁ h₁,h.entry ha 2 3 _ _ h₁ h₂,
    h.entry ha 3 2 _ _ h₂ h₁,h.entry ha 3 3 _ _ h₂ h₂]
  simp only [rotated₁,rotated₂,rot,connection,Lorentz.cov,id_eq,D,
    map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem shear (ha : Normal a) :
    shapeShear N F a (Φ x) = q x ^ 2 * shapeShear M E a x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.entries ha
  apply Complex.ext <;>
    simp only [shapeShear,h₁,h₂,h₃,h₄,sq,mul_re,mul_im] <;> ring

theorem scalar (ha : Normal a) :
    shapeScalar N F a (Φ x) = shapeScalar M E a x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.entries ha
  have hu := h.unit
  rw [normSq_apply] at hu
  apply Complex.ext <;> simp only [shapeScalar,h₁,h₂,h₃,h₄]
  · linear_combination ((rot M E 2 a 2 x + rot M E 3 a 3 x)/2) * hu
  · linear_combination ((rot M E 2 a 3 x - rot M E 3 a 2 x)/2) * hu

theorem correction :
    Spin.correction N F (Φ x) = Spin.correction M E x := by
  have hn := h.shear (a:=0) (.inl rfl)
  have hl := h.shear (a:=1) (.inr rfl)
  rw [shearN_eq,shearN_eq] at hn
  rw [shearL_eq,shearL_eq] at hl
  have hh := congrArg (starRingEnd ℂ) hl
  simp only [map_mul,map_pow,starRingEnd_apply,star_star] at hh
  have he : star (q x) * q x = 1 := by
    change (starRingEnd ℂ) (q x) * q x = 1
    rw [mul_comm,mul_conj,h.unit,ofReal_one]
  rw [Spin.correction,Spin.correction,hn,hh]
  linear_combination (star (q x) * q x + 1) * Cbar M E x * Bm M E x * he

end TransitionAt
end Vacuum.Geometry.Spin
