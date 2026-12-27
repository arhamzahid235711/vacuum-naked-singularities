module

public import Vacuum.Fixed.Meridian
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The old null frame at a point of the edge

Use the coordinate angular vectors rather than a unit dyad.
The Gram conditions and positive angular lengths determine
the decomposition of every vector. No transversal smoothness is
needed for this assertion.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Fixed.Meridian.Edge

abbrev Vec := Fin 4 → ℝ
abbrev Form := Vec →L[ℝ] Vec →L[ℝ] ℝ

structure Frame where
  g : Form
  G : Vec
  L : Vec
  E : Vec
  F : Vec
  M : ℝ
  N : ℝ
  sym : ∀ v w, g v w = g w v
  gGG : g G G = 0
  gGL : g G L = -2
  gGE : g G E = 0
  gGF : g G F = 0
  gLL : g L L = 0
  gLE : g L E = 0
  gLF : g L F = 0
  gEE : g E E = M
  gFF : g F F = N
  gEF : g E F = 0
  posM : 0 < M
  posN : 0 < N

namespace Frame
variable (b : Frame)

theorem gLG : b.g b.L b.G = -2 := by rw [b.sym,b.gGL]
theorem gEG : b.g b.E b.G = 0 := by rw [b.sym,b.gGE]
theorem gFG : b.g b.F b.G = 0 := by rw [b.sym,b.gGF]
theorem gEL : b.g b.E b.L = 0 := by rw [b.sym,b.gLE]
theorem gFL : b.g b.F b.L = 0 := by rw [b.sym,b.gLF]
theorem gFE : b.g b.F b.E = 0 := by rw [b.sym,b.gEF]

def synth : Vec →ₗ[ℝ] Vec where
  toFun v := v 0 • b.G + v 1 • b.L + v 2 • b.E + v 3 • b.F
  map_add' v w := by simp only [Pi.add_apply]; module
  map_smul' a v := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; module

theorem coordinates (v : Vec) :
    b.g b.L (b.synth v) = -2*v 0 ∧ b.g b.G (b.synth v) = -2*v 1 ∧
    b.g b.E (b.synth v) = b.M * v 2 ∧ b.g b.F (b.synth v) = b.N * v 3 := by
  simp [synth,b.gGG,b.gGL,b.gGE,b.gGF,b.gLL,b.gLE,b.gLF,b.gEE,b.gFF,b.gEF,b.gLG,b.gEG,b.gFG,b.gEL,
    b.gFL,b.gFE,mul_comm]

theorem span : Function.Surjective b.synth := by
  apply LinearMap.surjective_of_injective
  intro u v he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := b.coordinates u
  rw [he] at h₀ h₁ h₂ h₃
  obtain ⟨e₀,e₁,e₂,e₃⟩ := b.coordinates v
  funext i
  fin_cases i
  · exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) (h₀.symm.trans e₀)
  · exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) (h₁.symm.trans e₁)
  · exact mul_left_cancel₀ b.posM.ne' (h₂.symm.trans e₂)
  exact mul_left_cancel₀ b.posN.ne' (h₃.symm.trans e₃)

theorem components (v : Vec) : ∃ A B C D : ℝ,
    v = A • b.G + B • b.L + C • b.E + D • b.F := by
  obtain ⟨u,rfl⟩ := b.span v
  exact ⟨u 0,u 1,u 2,u 3,rfl⟩

end Frame
end Vacuum.Fixed.Meridian.Edge
