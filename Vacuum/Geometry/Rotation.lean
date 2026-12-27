module

public import Vacuum.Geometry.Along
public import Vacuum.Geometry.SpinFrame
import Mathlib.Tactic.Ring

/-!
Ricci rotation coefficients of a real null frame and their full
commutator identity. This version keeps all brackets, including
the transverse part of the bracket of two screen fields.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Filter
open scoped Topology

variable (M : Lorentz) (E : Tetrad)

/-- Rotational coefficient Ωᵢⱼₖ=g(∇ᵢEⱼ,Eₖ). -/
def rot (i j k : Slot) (x : Vec) : ℝ := connection M E x (E i x) j k

/-- Matrix of ∇ᵢ, the raised version of Ω. -/
def raised (x : Vec) (i j k : Slot) : ℝ := (coeff M E x (E i x)).matrix j k

structure FrameTwo (M : Lorentz) (E : Tetrad) (x : Vec) : Prop extends FrameAt M E x where
  regular : ∀ i, ContDiffAt ℝ 2 (E i) x

variable {M E} {x : Vec}

theorem FrameAt.skew (h : FrameAt M E x) (i j k : Slot) :
    rot M E i j k x = -rot M E i k j x :=
  h.connection_skew _ _ _

theorem FrameAt.diag (h : FrameAt M E x) (i j : Slot) : rot M E i j j x = 0 :=
  h.connection_diag _ _

theorem FrameAt.expand_along (h : FrameAt M E x) (i j : Slot) :
    M.along (E i) (E j) x = ∑ a, raised M E x i j a • E a x :=
  h.expand_cov _ _

theorem FrameTwo.rot_diff (h : FrameTwo M E x) (i j k : Slot) :
    DifferentiableAt ℝ (rot M E i j k) x :=
  M.pair_diff (σ:=id) h.here.inside differentiableAt_id
    (M.along_diff h.here.inside (h.diff i) (h.regular j)) (h.diff k)

theorem FrameTwo.D_rot (h : FrameTwo M E x) (i j k l : Slot) :
    D (E i x) (rot M E j k l) x =
      M.g x (M.along (E i) (M.along (E j) (E k)) x) (E l x) +
      ∑ a, raised M E x i l a * rot M E j k a x := by
  have hd := M.D_pair (σ:=id) h.here.inside differentiableAt_id
    (M.along_diff h.here.inside (h.diff j) (h.regular k)) (h.diff l) (E i x)
  change _ = M.g x (M.along (E i) (M.along (E j) (E k)) x) (E l x) +
    M.g x (M.along (E j) (E k) x) (M.along (E i) (E l) x) at hd
  rw [h.expand_along i l,map_sum] at hd
  simp only [map_smul,smul_eq_mul] at hd
  exact hd

theorem FrameAt.bracket (h : FrameAt M E x) (i j : Slot) :
    br (E i) (E j) x = ∑ a, (raised M E x i j a - raised M E x j i a) • E a x := by
  rw [M.br_eq h.here.inside,h.expand_along i j,h.expand_along j i]
  simp only [sub_smul,Finset.sum_sub_distrib]

theorem FrameAt.bracket_conn (h : FrameAt M E x) (i j k l : Slot) :
    M.g x (M.cov id (br (E i) (E j) x) (E k) x) (E l x) =
      ∑ a, (raised M E x i j a - raised M E x j i a) * rot M E a k l x := by
  rw [h.bracket]
  simp only [rot,connection,Lorentz.cov,id_eq,D,Fin.sum_univ_four,map_smul,
    smul_apply,map_add,add_apply,smul_eq_mul,mul_add]
  ring

/-- The second Cartan equation in non-coordinate components. -/
theorem FrameTwo.rotation (h : FrameTwo M E x) (i j k l : Slot) :
    D (E i x) (rot M E j k l) x - D (E j x) (rot M E i k l) x =
      components M E x i j l k +
      (∑ a, (raised M E x i j a - raised M E x j i a) * rot M E a k l x) +
      (∑ a, raised M E x i l a * rot M E j k a x) -
      (∑ a, raised M E x j l a * rot M E i k a x) := by
  have hc := M.along_comm h.here.inside (h.diff i) (h.diff j) (h.regular k)
  have he := congrArg (fun v => M.g x v (E l x)) hc
  simp only [map_sub,sub_apply,map_add,add_apply,h.bracket_conn] at he
  rw [h.D_rot,h.D_rot]
  unfold components Lorentz.rm
  linear_combination he

end Vacuum.Geometry.Spin
