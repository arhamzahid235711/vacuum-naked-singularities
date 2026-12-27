module

public import Vacuum.Geometry.OpticalFront
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The horizon transport of the outgoing form, the boost 1-form and the
expansion. These equations hold by differentiating the front identities
only in directions tangent to the front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

def projectedOne (M : Lorentz) (E : Tetrad) (x : Vec) (i : Slot)
    (w : Slot → Vec → ℝ) (j : Slot) : ℝ :=
  D (E i x) (w j) x - rot M E i j 2 x * w 2 x - rot M E i j 3 x * w 3 x

def kappa (M : Lorentz) (E : Tetrad) (x : Vec) : ℝ := -boost M E 1 x

def shearSquare (M : Lorentz) (E : Tetrad) (x : Vec) : ℝ :=
  (rot M E 2 1 2 x - rot M E 3 1 3 x)^2 / 2 +
    (rot M E 2 1 3 x + rot M E 3 1 2 x)^2 / 2

variable {M : Lorentz} {E : Tetrad} {x : Vec} {i j : Slot}

theorem FrameTwo.D_kappa (h : FrameTwo M E x) (a : Vec) :
    D a (kappa M E) x = D a (rot M E 1 0 1) x / 2 := by
  unfold kappa
  rw [D_neg_real,h.D_boost]
  ring

/-- First transport in G5. -/
theorem FrontAt.L_l (h : FrontAt M E x) (hi : i ≠ 0) (hj : j ≠ 0) :
    projected M E x 1 1 i j =
      kappa M E x * rot M E i 1 j x -
      (rot M E i 1 2 x * rot M E 2 1 j x + rot M E i 1 3 x * rot M E 3 1 j x) -
      components M E x i 1 j 1 := by
  have e := h.rotation 1 i 1 j
  simp only [Fin.sum_univ_four,h.D_acceleration hi hj,h.no_N (by decide : (1:Slot) ≠ 0) hi,
    sub_self,h.no_L,zero_mul,h.normal_terms _ _ _ (show Normal 1 from Or.inr rfl),
    h.raised_e _ _ (show Horizontal 2 from Or.inl rfl),
    h.raised_e _ _ (show Horizontal 3 from Or.inr rfl),h.pregeodesic hj,
    h.pregeodesic (by decide : (2:Slot) ≠ 0),h.pregeodesic (by decide : (3:Slot) ≠ 0)] at e
  have hr : components M E x i 1 j 1 = -components M E x 1 i j 1 :=
    M.rm_skew _ _ _ _ _
  rw [hr]
  unfold projected kappa
  simp [orientation] at e
  linear_combination e

/-- Second transport in G5. -/
theorem FrontAt.L_boost (h : FrontAt M E x) (hi : i ≠ 0) :
    projectedOne M E x 1 (boost M E) i =
      -D (E i x) (kappa M E) x -
      2*(rot M E i 1 2 x * boost M E 2 x + rot M E i 1 3 x * boost M E 3 x) -
      components M E x 1 i 1 0 / 2 := by
  have e := h.rotation 1 i 0 1
  simp only [Fin.sum_univ_four,h.no_N (by decide : (1:Slot) ≠ 0) hi,
    sub_self,h.no_L,zero_mul,h.normal_terms _ _ _ (show Normal 0 from Or.inl rfl),
    h.raised_e _ _ (show Horizontal 2 from Or.inl rfl),
    h.raised_e _ _ (show Horizontal 3 from Or.inr rfl),
    h.pregeodesic (by decide : (2:Slot) ≠ 0),h.pregeodesic (by decide : (3:Slot) ≠ 0),
    h.rot_symm 1 2,h.rot_symm 1 3] at e
  simp [orientation,boost] at e
  unfold projectedOne
  rw [h.D_kappa,h.D_boost]
  unfold boost
  linear_combination -e/2

/-- The non-affine Raychaudhuri equation on the front. -/
theorem FrontAt.L_trace (h : FrontAt M E x) (hv : M.IsVacuum) :
    D (E 1 x) (trL M E) x =
      kappa M E x * trL M E x - (trL M E x)^2/2 - shearSquare M E x := by
  have he2 := h.L_l (by decide : (2:Slot) ≠ 0) (by decide : (2:Slot) ≠ 0)
  have he3 := h.L_l (by decide : (3:Slot) ≠ 0) (by decide : (3:Slot) ≠ 0)
  simp [projected,h.here.table hv,write,code,table,h.diag,h.skew 1 3 2,
    h.l_symmetric (by decide : (3:Slot) ≠ 0) (by decide : (2:Slot) ≠ 0)] at he2 he3
  unfold trL shearSquare
  rw [D_add _ (h.rot_diff 2 1 2) (h.rot_diff 3 1 3),
    h.l_symmetric (by decide : (3:Slot) ≠ 0) (by decide : (2:Slot) ≠ 0)]
  linear_combination he2 + he3

/-- The vertical commutator on the front has only horizontal terms. -/
theorem FrontAt.br_L (h : FrontAt M E x) (hi : i ≠ 0) :
    br (E 1) (E i) x =
      (rot M E 1 i 2 x - rot M E i 1 2 x) • E 2 x +
      (rot M E 1 i 3 x - rot M E i 1 3 x) • E 3 x := by
  rw [h.bracket]
  simp only [Fin.sum_univ_four,h.no_N (by decide : (1:Slot) ≠ 0) hi,sub_self,
    h.no_L,h.raised_e _ _ (show Horizontal 2 from Or.inl rfl),
    h.raised_e _ _ (show Horizontal 3 from Or.inr rfl),zero_smul,zero_add]

end Vacuum.Geometry.Spin
