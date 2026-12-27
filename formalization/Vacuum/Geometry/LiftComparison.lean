module

public import Vacuum.Geometry.LiftWords
public import Vacuum.Geometry.SpinRegular
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The commuted equation with distinct physical and reference frames.
The generator hypotheses are on the reference only. The physical
field is measured Riemann curvature of the vacuum metric.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Lie

open Filter Complex
open scoped Topology

def rawJet (E : Tetrad) (Y : Vec → Pack) (x : Vec) : Jet :=
  fun i => D (E i x) Y x

def principalPart (E : Tetrad) (Y : Vec → Pack) (x : Vec) : Rows :=
  symbol (rawJet E Y x)

def algebraic (M : Lorentz) (E : Tetrad) (x : Vec) (Y : Pack) : Rows :=
  symbol (fun i => action (omega M E i x) Y)

def model (U : Polar) (Y : Pack) : Rows :=
  (fun i => U.Lrow i (Y i.castSucc) (Y i.succ),
    fun i => U.Nrow i (Y i.castSucc) (Y i.succ))

def residual (M N : Lorentz) (E F : Tetrad) (Y : Vec → Pack) (x : Vec) : Rows :=
  (algebraic M E x (Y x) - algebraic N F x (Y x)) - principalPart (E-F) Y x

variable {M N : Lorentz} {E F : Tetrad} {x : Vec} {I : List Generator}
    {Y : Vec → Pack} {U : Polar}

theorem split (M : Lorentz) (E : Tetrad) (Y : Vec → Pack) (x : Vec) :
    operator M E Y x = principalPart E Y x - algebraic M E x (Y x) :=
  symbol_sub _ _

theorem principal_sub (E F : Tetrad) (Y : Vec → Pack) (x : Vec) :
    principalPart (E-F) Y x = principalPart E Y x - principalPart F Y x := by
  have he : rawJet (E-F) Y x = rawJet E Y x - rawJet F Y x := by
    funext i
    simp only [rawJet,Pi.sub_apply,D,map_sub]
  rw [principalPart,he,symbol_sub]; rfl

theorem omega_def (M : Lorentz) (E : Tetrad) (i : Slot) (x : Vec) :
    omega M E i x = (coeff M E x (E i x)).matrix := rfl

theorem vacuum_operator (h : FrameAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) :
    operator M E (W M E) x = 0 := by
  have hd : DifferentiableAt ℝ (W M E) x := differentiableAt_pi.mpr (h.W_diff h₃)
  have hc (v : Vec) : D v (W M E) x = dW M E x v := funext (D_pi v hd)
  have he : covJet M E (W M E) x = fun i => read (covSlots M E x i) := by
    funext i
    rw [covJet,covSlot,hc,h.dW_eq hv h₃,omega_def,action_matrix,add_sub_cancel_right]
    rfl
  have hp := principal (covSlots M E x) (fun _ => h.here.cov_weyl hv h₃ _) (h.here.bianchi h₃)
  rw [operator,he]
  exact Prod.ext (funext fun i => (hp i).1) (funext fun i => (hp i).2)

theorem vacuum_residual (h : FrameAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) (N : Lorentz) (F : Tetrad) :
    operator N F (W M E) x = residual M N E F (W M E) x := by
  have he := vacuum_operator h hv h₃
  rw [split] at he
  rw [split,residual,principal_sub,sub_eq_zero.mp he]
  abel

theorem polar_algebraic (h : PolarAt N F x U) (Y : Pack) :
    algebraic N F x Y = model U Y := by
  have hn : coeff N F x (F 0 x) = ⟨0,0,0,0,0,0⟩ := by
    simp [coeff,h.parallel.connection_zero]
  apply Prod.ext <;> funext i <;> fin_cases i <;> apply Complex.ext <;>
    simp [algebraic,symbol,alongL,alongN,model,omega_def,action_matrix,
      h.alongL,h.first,h.second,hn,Polar.Lrow,Polar.Nrow,Polar.Am,
      Polar.Abar,term,Coefficients.A,Coefficients.B,Coefficients.C,next,prev] <;> ring

/-- Physical first-order derivatives and model zeroth-order terms.
There is no Lie symmetry assumption on the physical frame. -/
theorem commuted_vacuum (r : Ready I F x) (h : FrameTwo M E x) (hv : M.IsVacuum)
    (hg : ContDiffAt ℝ (↑(I.length + 3 : ℕ)) M.g x)
    (he : ∀ i, ContDiffAt ℝ (↑(I.length + 1 : ℕ)) (E i) x)
    (hf : FrameTwo N F x) (hp : PolarAt N F x U) :
    principalPart E (lifted I (W M E)) x - model U (lifted I (W M E) x) =
      transported I (residual M N E F (W M E)) x +
        principalPart (E-F) (lifted I (W M E)) x := by
  have hreg : ContDiffAt ℝ (↑(I.length + 1 : ℕ)) (W M E) x := by
    refine contDiffAt_pi.mpr (W_regular h.here.inside ?_ he)
    rw [show I.length+3 = I.length+1+1+1 by omega] at hg
    simpa only [Nat.cast_add,Nat.cast_one] using hg
  have hfin (n : ℕ) : (↑n : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by simp
  have eq : operator N F (W M E) =ᶠ[𝓝 x] residual M N E F (W M E) := by
    filter_upwards [h.frame_near,hg.eventually (hfin _)] with y hy ha
    exact vacuum_residual hy hv (ha.of_le (by simp)) N F
  rw [← transported_congr I eq,← r.intertwine hf hreg,split,polar_algebraic hp,principal_sub]
  abel

end Vacuum.Geometry.Spin.Lie
