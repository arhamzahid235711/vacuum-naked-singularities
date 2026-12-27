module

public import Vacuum.Geometry.RoundLift
public import Vacuum.Geometry.ShellHierarchy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The basis used for the ordered commutations changes by a sign per
generator. These signs multiply through arbitrary words, including
the scalar commutations of the correction.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Filter Complex
open scoped Topology

def stretch (a : ℝ) (b : Direction) : Direction := ⟨a*b.s,a*b.t,a*b.z⟩

def rescale (a : ℝ) (m : Mode) : Mode :=
  ⟨a*m.dilation,stretch a m.boost,stretch a m.rotation⟩

def parity : Fin 7 → ℝ := ![1,1,-1,-1,1,-1,-1]

def wordSign : Index → ℂ
  | [] => 1
  | i::J => parity i * wordSign J

theorem parity_sq (i : Fin 7) : (parity i : ℂ) * parity i = 1 := by
  fin_cases i <;> simp [parity]

theorem wordSign_norm (I : Index) : normSq (wordSign I) = 1 := by
  induction I with
  | nil => simp [wordSign]
  | cons i I ih => fin_cases i <;> simp [wordSign,parity,ih]

theorem counterpart_basis (i : Fin 7) :
    counterpart (basisMode i) = rescale (parity i) (basisMode i) := by
  fin_cases i <;> simp [counterpart,basisMode,opposite,rescale,stretch,parity]

variable (a : ℝ) (m : Mode) (x : Vec)

theorem rescale_vector : (rescale a m).vector x = a • m.vector x := by
  funext i
  fin_cases i <;> simp [rescale,stretch,Mode.vector,Direction.harmonic,Direction.grad₁,
    Direction.grad₂,Direction.numerator] <;> ring

theorem rescale_spin :
    ((rescale a m).spin x).A = a * (m.spin x).A ∧
    ((rescale a m).spin x).B = a * (m.spin x).B ∧
    ((rescale a m).spin x).C = a * (m.spin x).C := by
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp [Mode.spin,Coefficients.A,Coefficients.B,Coefficients.C,rescale,stretch,
      Direction.harmonic,Direction.grad₁,Direction.grad₂,Direction.numerator,Direction.twist] <;>
    ring

theorem rescale_lift (Y : Vec → Pack) (j : Fin 5) :
    (rescale a m).generator.lift Y x j = a * m.generator.lift Y x j := by
  obtain ⟨ha,hb,hc⟩ := rescale_spin a m x
  have hh (b : Mode) : Lie.project (b.generator.A x) = b.spin x := rfl
  have ht (b : Mode) : b.generator.Z x = b.vector x := rfl
  simp only [Lie.Generator.lift,Pi.add_apply,Lie.action,hh,term,ha,hb,hc,ht,rescale_vector,
    D,map_smul,Pi.smul_apply,real_smul]
  ring

theorem rescale_travel (f : Scalar) :
    travel (rescale a m) f x = a * travel m f x := by
  simp only [travel,rescale_vector,D,map_smul,real_smul]

end Vacuum.Geometry.Spin.Spherical.Round
