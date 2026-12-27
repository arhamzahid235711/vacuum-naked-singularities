module

public import Vacuum.Geometry.SpinAction
public import Vacuum.Geometry.SpinCurvature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Derive (G1) of MS-2e from the normalization of a differentiable real
frame on a neighborhood. No assumption of integrability of the screen
distribution is used.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Filter
open scoped Topology

def normalGram : Slot → Slot → ℝ :=
  ![![0,-2,0,0],![-2,0,0,0],![0,0,1,0],![0,0,0,1]]

def connection (M : Lorentz) (E : Tetrad) (x u : Vec) (i j : Slot) : ℝ :=
  M.g x (M.cov id u (E i) x) (E j x)

def coeff (M : Lorentz) (E : Tetrad) (x u : Vec) : Coefficients :=
  let G := connection M E x u
  ⟨-G 0 1 / 2, G 0 2, G 0 3, G 1 2, G 1 3, G 2 3⟩

def ParallelN (M : Lorentz) (E : Tetrad) (x : Vec) : Prop :=
  ∀ i, M.cov id (E 0 x) (E i) x = 0

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem NullAt.gram (h : NullAt M E x) (i j : Slot) :
    M.g x (E i x) (E j x) = normalGram i j := by
  have h02 : M.g x (E 0 x) (E 2 x) = 0 := (M.g_symm h.inside _ _).trans (h.screen.orth 0)
  have h03 : M.g x (E 0 x) (E 3 x) = 0 := (M.g_symm h.inside _ _).trans (h.screen.orth 1)
  have h12 : M.g x (E 1 x) (E 2 x) = 0 := (M.g_symm h.inside _ _).trans (h.partner.orth 0)
  have h13 : M.g x (E 1 x) (E 3 x) = 0 := (M.g_symm h.inside _ _).trans (h.partner.orth 1)
  have hs (u v : Fin 2) := congrFun (congrFun h.unit u) v
  have h22 : M.g x (E 2 x) (E 2 x) = 1 := hs 0 0
  have h23 : M.g x (E 2 x) (E 3 x) = 0 := hs 0 1
  have h33 : M.g x (E 3 x) (E 3 x) = 1 := hs 1 1
  fin_cases i <;> fin_cases j <;>
    simp [normalGram, h.screen.null,h.partner.null,h.partner.paired,h02,h03,h12,h13,h22,h23,h33,
      M.g_symm h.inside (E 1 x) (E 0 x),M.g_symm h.inside (E 2 x) (E 0 x),
      M.g_symm h.inside (E 2 x) (E 1 x),M.g_symm h.inside (E 3 x) (E 0 x),
      M.g_symm h.inside (E 3 x) (E 1 x),M.g_symm h.inside (E 3 x) (E 2 x)]

theorem NullAt.expand (h : NullAt M E x) (v : Vec) :
    v = (-M.g x v (E 1 x) / 2) • E 0 x + (-M.g x v (E 0 x) / 2) • E 1 x +
      M.g x v (E 2 x) • E 2 x + M.g x v (E 3 x) • E 3 x := by
  have he := h.screen.expand h.partner v
  have hd (i : Fin 2) :
      M.screenDual x (screenVectors E x) i v = M.g x v (screenVectors E x i) := by
    rw [M.screenDual_apply, h.unit, M.g_symm h.inside v]
    simp [Matrix.one_apply]
  rw [M.g_symm h.inside (E 1 x),M.g_symm h.inside (E 0 x), Lorentz.project,
    Fin.sum_univ_two, hd, hd, ← add_assoc] at he
  exact he

theorem FrameAt.connection_skew (h : FrameAt M E x) (u : Vec) (i j : Slot) :
    connection M E x u i j = -connection M E x u j i := by
  have he : M.pair id (E i) (E j) =ᶠ[𝓝 x] fun _ => normalGram i j :=
    h.near.mono fun _ hy => hy.gram i j
  have hd := M.D_pair (σ := id) h.here.inside differentiableAt_id (h.diff i) (h.diff j) u
  rw [D_congr he u, D_const] at hd
  simp only [Lorentz.pair,id_eq] at hd
  rw [M.g_symm h.here.inside (E i x)] at hd
  exact eq_neg_of_add_eq_zero_left hd.symm

theorem FrameAt.connection_diag (h : FrameAt M E x) (u : Vec) (i : Slot) :
    connection M E x u i i = 0 := by
  linear_combination (h.connection_skew u i i) / 2

/-- The complete connection matrix, in the signature −+++. -/
theorem FrameAt.expand_cov (h : FrameAt M E x) (u : Vec) (i : Slot) :
    M.cov id u (E i) x = ∑ j, (coeff M E x u).matrix i j • E j x := by
  have e := h.here.expand (M.cov id u (E i) x)
  change _ = (-connection M E x u i 1 / 2) • E 0 x +
    (-connection M E x u i 0 / 2) • E 1 x +
    connection M E x u i 2 • E 2 x + connection M E x u i 3 • E 3 x at e
  apply e.trans
  fin_cases i <;> simp [coeff,Coefficients.matrix,Fin.sum_univ_four,h.connection_diag,
    h.connection_skew u 1 0,h.connection_skew u 2 0,h.connection_skew u 3 0,
    h.connection_skew u 2 1,h.connection_skew u 3 1,h.connection_skew u 3 2,neg_div]

theorem ParallelN.connection_zero (h : ParallelN M E x) (i j : Slot) :
    connection M E x (E 0 x) i j = 0 := by
  simp [connection,h i]

theorem ParallelN.terms_zero (h : ParallelN M E x) (W : Pack) (i : Fin 5) :
    let c := coeff M E x (E 0 x)
    term c.A c.B c.C W i = 0 := by
  simp [term,coeff,Coefficients.A,Coefficients.B,Coefficients.C,h.connection_zero,
    show (⟨0,0⟩:ℂ) = 0 by rfl]

end Vacuum.Geometry.Spin
