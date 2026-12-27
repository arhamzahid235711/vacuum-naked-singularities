module

public import Vacuum.Geometry.WeightedPairs
public import Vacuum.Geometry.OpticalFront
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Physical divergence and characteristic boundary values for the four
vacuum pairs. In particular, the v flux sees no correction at all.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex
open scoped Topology

variable (M : Lorentz) (E : Tetrad) (x : Vec)

def physicalL (i : Slot) : ℂ :=
  TL M E x i.castSucc - Tm M E x i.succ +
    if i = 1 then mD E x (correction M E) else 0

def physicalN (i : Slot) : ℂ :=
  if i = 1 then correctedSource M E x else -TbarM M E x i.castSucc

def physicalCurrent (k : Vec → Weights) : Vec :=
  weighted E k (W M E) (correction M E) x

variable {M E x}

theorem OpticalAt.physical_pairs (h : OpticalAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) (i : Slot) :
    principalL E (left (W M E) i) (right (W M E) (correction M E) i) x = physicalL M E x i ∧
    principalN E (left (W M E) i) (right (W M E) (correction M E) i) x = physicalN M E x i := by
  by_cases hi : i = 1
  · subst i
    simp only [physicalL,physicalN,ite_true]
    exact h.corrected_pair hv h₃
  · unfold right
    simp [physicalL,physicalN,hi]
    exact h.bianchi_pairs hv h₃ h.parallel_here i

theorem OpticalAt.physical_bulk (h : OpticalAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) {k : Vec → Weights}
    (hk : ∀ i, DifferentiableAt ℝ (fun y => k y i) x) (U : Polar) :
    M.divergence (fun y => physicalCurrent M E y k) x =
      modelBulk (jet E k x) U (W M E x) (correction M E x) +
      residualBulk M E x U (k x) (W M E x) (correction M E x)
        (physicalL M E x) (physicalN M E x) :=
  h.weighted_divergence hk (h.W_diff h₃) h.correction_diff U _ _
    (fun i => (h.physical_pairs hv h₃ i).1) (fun i => (h.physical_pairs hv h₃ i).2)

def vFlux (k : Weights) (Y : Pack) : ℝ := ∑ i, k i * normSq (Y i.castSucc)

def uFlux (k : Weights) (Y : Pack) (P : ℂ) : ℝ :=
  ∑ i, k i * normSq (secondSlot Y P i)

/-- Physical v-flux with the normalized gradient. -/
theorem NullAt.vFlux (h : NullAt M E x) {v : Vec → ℝ}
    (hg : ∀ u, M.g x (E 0 x) u = -2 * D u v x)
    (k : Vec → Weights) (Y : Vec → Pack) (P : Vec → ℂ) :
    D (weighted E k Y P x) v x = vFlux (k x) (Y x) := by
  have he := hg (weighted E k Y P x)
  rw [M.g_symm h.inside] at he
  have hp (i : Slot) := (h.current_pairings (left Y i) (right Y P i)).1
  unfold weighted at he ⊢
  simp only [Fin.sum_univ_four,map_add,map_smul,smul_apply,smul_eq_mul,add_apply,hp] at he
  simp only [Spin.vFlux,Fin.sum_univ_four]
  unfold left at he ⊢
  linear_combination he/2

theorem FrontAt.uFlux (h : FrontAt M E x)
    (k : Vec → Weights) (Y : Vec → Pack) (P : Vec → ℂ) :
    weighted E k Y P x 0 = uFlux (k x) (Y x) (P x) := by
  simp [weighted,pairCurrent,Spin.uFlux,right,secondSlot,Fin.sum_univ_four,h.adapted_here]

theorem vFlux_eq (k : Weights) (Y : Pack) :
    vFlux k Y = k 0 * normSq (Y 0) + k 1 * normSq (Y 1) +
      k 2 * normSq (Y 2) + k 3 * normSq (Y 3) := by
  rw [vFlux,Fin.sum_univ_four]
  rfl

theorem uFlux_eq (k : Weights) (Y : Pack) (P : ℂ) :
    uFlux k Y P = k 0 * normSq (Y 1) + k 1 * normSq (Y 2-P) +
      k 2 * normSq (Y 3) + k 3 * normSq (Y 4) := by
  rw [uFlux,Fin.sum_univ_four]
  simp [secondSlot]

end Vacuum.Geometry.Spin
