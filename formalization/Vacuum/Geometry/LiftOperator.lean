module

public import Vacuum.Geometry.LiftCalculus
import Mathlib.Tactic.Abel

/-!
Exact lift of the uncorrected first-order spin operator. In any C²
null frame adapted to the infinitesimal homothety, the lifted
derivatives intertwine. The equation lift has the extra scale term.
The proof does not impose an equation on the input spinor.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

def Generator.lift (G : Generator) (Y : Vec → Pack) (x : Vec) : Pack :=
  D (G.Z x) Y x + action (G.A x) (Y x)

def Generator.rows (G : Generator) (R : Vec → Rows) (x : Vec) : Rows :=
  D (G.Z x) R x + primed (G.A x) (R x) + G.scale • R x

def covSlot (M : Lorentz) (E : Tetrad) (Y : Vec → Pack) (i : Slot) (x : Vec) : Pack :=
  D (E i x) Y x - action (omega M E i x) (Y x)

def covJet (M : Lorentz) (E : Tetrad) (Y : Vec → Pack) (x : Vec) : Jet :=
  fun i => covSlot M E Y i x

def operator (M : Lorentz) (E : Tetrad) (Y : Vec → Pack) (x : Vec) : Rows :=
  symbol (covJet M E Y x)

variable {M : Lorentz} {E : Tetrad} {x : Vec} {G : Generator} {Y : Vec → Pack}

theorem covJet_diff (h : FrameTwo M E x) (hy : ContDiffAt ℝ 2 Y x) :
    DifferentiableAt ℝ (covJet M E Y) x := by
  apply differentiableAt_pi.mpr
  intro i
  exact (directional_diff hy (h.diff i)).fun_sub
    (action_diff (omega_diff h i) (hy.differentiableAt (by norm_num)))

theorem D_covSlot (h : FrameTwo M E x) (hy : ContDiffAt ℝ 2 Y x) (v : Vec) (i : Slot) :
    D v (covJet M E Y) x i =
      D v (fun y => D (E i y) Y y) x -
        (action (dMat (omega M E i) v x) (Y x) + action (omega M E i x) (D v Y x)) := by
  have hd := hy.differentiableAt (by norm_num)
  rw [D_pi v (covJet_diff h hy)]
  unfold covJet covSlot
  rw [D_sub _ (directional_diff hy (h.diff i)) (action_diff (omega_diff h i) hd),
    D_action _ (omega_diff h i) hd]

namespace Adapted

variable (g : Adapted G E x)
include g

theorem D_lift (hy : ContDiffAt ℝ 2 Y x) (v : Vec) :
    D v (G.lift Y) x =
      D v (fun y => D (G.Z y) Y y) x +
        (action (dMat G.A v x) (Y x) + action (G.A x) (D v Y x)) := by
  have hd := hy.differentiableAt (by norm_num)
  unfold Generator.lift
  rw [D_add _ (directional_diff hy (g.vector.differentiableAt (by norm_num)))
    (action_diff g.matrix hd),D_action _ g.matrix hd]

theorem shift_cov (M : Lorentz) (Y : Vec → Pack) (i : Slot) :
    indexAction (G.F x) (covJet M E Y x) i =
      D (br (E i) G.Z x) Y x -
      action (∑ k, G.F x i k • omega M E k x) (Y x) := by
  rw [g.bracket_here,basis_apply,action_sum]
  simp only [indexAction,covJet,covSlot,action_smul,smul_sub,Finset.sum_sub_distrib,
    D,map_sum,map_smul]

theorem act_change (h : FrameTwo M E x) (i : Slot) (U : Pack) :
    action (dMat G.A (E i x) x) U + action (dMat (omega M E i) (G.Z x) x) U +
    (action (G.A x) (action (omega M E i x) U) -
      action (omega M E i x) (action (G.A x) U)) +
    action (∑ k, G.F x i k • omega M E k x) U = 0 := by
  rw [← action_cross g.skew_here (omega_skew M E i x),← action_add,← action_add,
    ← action_add]
  exact (congrArg (fun A => action A U) (g.change_zero h i)).trans (action_zero U)

theorem cov_lift_slot (h : FrameTwo M E x) (hy : ContDiffAt ℝ 2 Y x) (i : Slot) :
    covSlot M E (G.lift Y) i x =
      D (G.Z x) (covJet M E Y) x i +
      action (G.A x) (covSlot M E Y i x) +
      indexAction (G.F x) (covJet M E Y x) i := by
  have hb := br_apply hy (h.diff i) (g.vector.differentiableAt (by norm_num))
  rw [D_covSlot h hy,g.shift_cov]
  unfold covSlot
  rw [g.D_lift hy,Generator.lift,action_right,action_sub,← hb]
  apply sub_eq_zero.mp
  exact Eq.trans (by abel) (g.act_change h i (Y x))

theorem cov_lift (h : FrameTwo M E x) (hy : ContDiffAt ℝ 2 Y x) :
    covJet M E (G.lift Y) x = D (G.Z x) (covJet M E Y) x +
      jetAction (G.A x) (covJet M E Y x) + G.scale • covJet M E Y x := by
  funext i
  rw [show covJet M E (G.lift Y) x i = _ from g.cov_lift_slot h hy i,
    Generator.F,index_full]
  simp only [Pi.add_apply,Pi.smul_apply,jetAction,covJet]
  abel

theorem intertwine (h : FrameTwo M E x) (hy : ContDiffAt ℝ 2 Y x) :
    operator M E (G.lift Y) x = G.rows (operator M E Y) x := by
  unfold operator Generator.rows
  rw [g.cov_lift h hy,symbol_add,symbol_add,symbol_smul,contraction g.skew_here,
    D_symbol _ (covJet_diff h hy)]

end Adapted
end Vacuum.Geometry.Spin.Lie
