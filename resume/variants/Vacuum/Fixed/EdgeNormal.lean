module

public import Vacuum.Fixed.EdgeFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Null rotation for the new angular cut
-/

@[expose] public section
noncomputable section
namespace Vacuum.Fixed.Meridian.Edge.Frame

variable (b : Frame)

theorem unique {v : Vec} (hg : b.g b.G v = -2) (he : b.g b.E v = 0)
    (hf : b.g b.F v = 0) (hn : b.g v v = 0) : v = b.L := by
  obtain ⟨A,B,C,D,rfl⟩ := b.components v
  simp [b.gGG,b.gGL,b.gGE,b.gGF] at hg
  have hb : B = 1 := by linarith
  have hc : C = 0 := by
    simp [b.gEG,b.gEL,b.gEE,b.gEF,b.posM.ne'] at he
    exact he
  have hd : D = 0 := by
    simp [b.gFG,b.gFL,b.gFE,b.gFF,b.posN.ne'] at hf
    exact hf
  subst B C D
  simp [b.gGG,b.gGL,b.gLG,b.gLL] at hn
  have ha : A = 0 := by linarith
  simp [ha]

def W (z : ℝ) := b.E + z • b.G

def outgoing (z : ℝ) := b.L + (2*z/b.M) • b.E + (z^2/b.M) • b.G

theorem outgoing_pair (z : ℝ) (v : Vec) :
    b.g (b.outgoing z) v =
      b.g b.L v + (2*z/b.M)*b.g b.E v + (z^2/b.M)*b.g b.G v := by
  simp [outgoing]

theorem outgoing_G (z : ℝ) : b.g (b.outgoing z) b.G = -2 := by
  simp [b.outgoing_pair,b.gLG,b.gEG,b.gGG]

theorem outgoing_L (z : ℝ) : b.g (b.outgoing z) b.L = -2*(z^2/b.M) := by
  simp [b.outgoing_pair,b.gLL,b.gEL,b.gGL]
  ring

theorem outgoing_E (z : ℝ) : b.g (b.outgoing z) b.E = 2*z := by
  simp [b.outgoing_pair,b.gLE,b.gEE,b.gGE,b.posM.ne']

theorem outgoing_F (z : ℝ) : b.g (b.outgoing z) b.F = 0 := by
  simp [b.outgoing_pair,b.gLF,b.gEF,b.gGF]

theorem outgoing_null (z : ℝ) : b.g (b.outgoing z) (b.outgoing z) = 0 := by
  conv => lhs; arg 2; unfold outgoing
  simp only [map_add,map_smul,smul_eq_mul,b.outgoing_L,b.outgoing_E,b.outgoing_G]
  ring

def shifted (z : ℝ) : Frame where
  g := b.g
  G := b.G
  L := b.outgoing z
  E := b.W z
  F := b.F
  M := b.M
  N := b.N
  sym := b.sym
  gGG := b.gGG
  gGL := by rw [b.sym,b.outgoing_G]
  gGE := by simp [W,b.gGE,b.gGG]
  gGF := b.gGF
  gLL := b.outgoing_null z
  gLE := by simp [W,b.outgoing_E,b.outgoing_G]; ring
  gLF := b.outgoing_F z
  gEE := by simp [W,b.gEE,b.gEG,b.gGE,b.gGG]
  gFF := b.gFF
  gEF := by simp [W,b.gEF,b.gGF]
  posM := b.posM
  posN := b.posN

end Vacuum.Fixed.Meridian.Edge.Frame
