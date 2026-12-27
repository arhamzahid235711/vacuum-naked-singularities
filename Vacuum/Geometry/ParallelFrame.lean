module

public import Vacuum.Geometry.Rotation
public import Vacuum.Geometry.SpinDerivative
import Mathlib.Tactic.Ring

/-!
The optical N-gradient in a parallel null frame. Transport equations
are derived for all rotation coefficients, including the screen twist.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Filter
open scoped Topology

/-- The gauge is imposed only near the evaluation point. -/
structure OpticalAt (M : Lorentz) (E : Tetrad) (x : Vec) : Prop extends FrameTwo M E x where
  parallel : ∀ᶠ y in 𝓝 x, ParallelN M E y
  gradient : ∃ v : Vec → ℝ, ContDiffAt ℝ 2 v x ∧
    ∀ᶠ y in 𝓝 x, ∀ u, M.g y (E 0 y) u = -2 * D u v y

/-- Coefficient of N in ∇ᵢN, including h(1)=−κ. -/
def boost (M : Lorentz) (E : Tetrad) (i : Slot) (x : Vec) : ℝ :=
  -rot M E i 0 1 x / 2

def trN (M : Lorentz) (E : Tetrad) (x : Vec) : ℝ :=
  rot M E 2 0 2 x + rot M E 3 0 3 x

def trL (M : Lorentz) (E : Tetrad) (x : Vec) : ℝ :=
  rot M E 2 1 2 x + rot M E 3 1 3 x

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem ParallelN.raised_zero (h : ParallelN M E x) (i j : Slot) :
    raised M E x 0 i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [raised,coeff,Coefficients.matrix,h.connection_zero]

theorem ParallelN.rot_zero (h : ParallelN M E x) (i j : Slot) :
    rot M E 0 i j x = 0 := h.connection_zero _ _

theorem OpticalAt.parallel_here (h : OpticalAt M E x) : ParallelN M E x :=
  h.parallel.self_of_nhds

theorem OpticalAt.rot_symm (h : OpticalAt M E x) (i j : Slot) :
    rot M E i 0 j x = rot M E j 0 i x := by
  obtain ⟨_,hv,he⟩ := h.gradient
  exact M.optical_symmetric h.here.inside hv (h.diff 0) he _ _

theorem OpticalAt.nL (h : OpticalAt M E x) (i : Slot) :
    rot M E 1 0 i x = -2 * boost M E i x := by
  rw [h.rot_symm, boost]
  ring

theorem FrameTwo.frame_near (h : FrameTwo M E x) : ∀ᶠ y in 𝓝 x, FrameAt M E y := by
  have hd (i : Slot) := (h.regular i).eventually (by simp)
  filter_upwards [eventually_eventually_nhds.mpr h.near,
    eventually_all.mpr hd] with y hy hd'
  exact ⟨hy, fun i => (hd' i).differentiableAt (by norm_num)⟩

theorem FrameTwo.D_skew (h : FrameTwo M E x) (a : Vec) (i j k : Slot) :
    D a (rot M E i j k) x = -D a (rot M E i k j) x := by
  have he : rot M E i j k =ᶠ[𝓝 x] fun y => -rot M E i k j y :=
    h.frame_near.mono fun _ hy => hy.skew i j k
  rw [D_congr he, D_neg_real]

theorem FrameTwo.D_boost (h : FrameTwo M E x) (a : Vec) (i : Slot) :
    D a (boost M E i) x = -D a (rot M E i 0 1) x / 2 := by
  unfold boost
  rw [D_div (f:=fun y => -rot M E i 0 1 y) (h.rot_diff i 0 1).neg, D_neg_real]

theorem OpticalAt.D_zero (h : OpticalAt M E x) (u : Vec) (i j : Slot) :
    D u (rot M E 0 i j) x = 0 := by
  have he : rot M E 0 i j =ᶠ[𝓝 x] fun _ => 0 :=
    h.parallel.mono fun _ hy => hy.rot_zero i j
  rw [D_congr he,D_const]

/-- G2 for the coordinate fields, in an arbitrary chart. -/
theorem OpticalAt.br_N (h : OpticalAt M E x) (i : Slot) :
    br (E 0) (E i) x =
      -boost M E i x • E 0 x - rot M E i 0 2 x • E 2 x - rot M E i 0 3 x • E 3 x := by
  rw [h.bracket]
  simp only [h.parallel_here.raised_zero,Fin.sum_univ_four]
  simp [raised,coeff,Coefficients.matrix,boost,rot,sub_eq_add_neg]

theorem OpticalAt.coordinates (h : OpticalAt M E x) (i : Slot)
    (hc : ∀ᶠ y in 𝓝 x, E 0 y = E 0 x) :
    D (E 0 x) (E i) x =
      -boost M E i x • E 0 x - rot M E i 0 2 x • E 2 x - rot M E i 0 3 x • E 3 x := by
  have he : E 0 =ᶠ[𝓝 x] fun _ => E 0 x := hc
  simpa only [br,D_congr he (E i x),D_const,sub_zero] using h.br_N i

/-- G2 for every connection coefficient. -/
theorem OpticalAt.transport (h : OpticalAt M E x) (i j k : Slot) :
    D (E 0 x) (rot M E i j k) x =
      components M E x 0 i k j - rot M E i 0 2 x * rot M E 2 j k x -
        rot M E i 0 3 x * rot M E 3 j k x := by
  have he := h.rotation 0 i j k
  simp only [h.D_zero,sub_zero,Fin.sum_univ_four,h.parallel_here.raised_zero,
    h.parallel_here.rot_zero,zero_mul,mul_zero,add_zero,zero_add,zero_sub] at he
  rw [he]
  simp [raised,coeff,Coefficients.matrix,rot]
  ring

theorem NullAt.table (h : NullAt M E x) (hv : M.IsVacuum) :
    components M E x = write (W M E x) := (h.weyl hv).reconstruct

/-- Null Raychaudhuri in this frame. No screen integrability for L. -/
theorem OpticalAt.N_trace (h : OpticalAt M E x) (hv : M.IsVacuum) :
    D (E 0 x) (trN M E) x =
      -(rot M E 2 0 2 x ^ 2 + 2 * rot M E 2 0 3 x ^ 2 + rot M E 3 0 3 x ^ 2) := by
  unfold trN
  rw [D_add _ (h.rot_diff 2 0 2) (h.rot_diff 3 0 3), h.transport, h.transport,
    h.rot_symm 3 2,h.here.table hv]
  simp [write,code,table]
  ring

/-- The scalar boost equation in G3. -/
theorem OpticalAt.N_boost_L (h : OpticalAt M E x) :
    D (E 0 x) (boost M E 1) x = -components M E x 0 1 1 0 / 2 +
      2*(boost M E 2 x ^ 2 + boost M E 3 x ^ 2) := by
  rw [h.D_boost,h.transport,h.rot_symm 1 2,h.rot_symm 1 3]
  unfold boost
  ring

end Vacuum.Geometry.Spin
