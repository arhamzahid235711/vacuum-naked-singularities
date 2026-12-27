module

public import Vacuum.Geometry.RoundWords
import Mathlib.Tactic.Ring

/-!
Naturality of the physical shell current. This includes the exceptional
second row where the corrected Weyl entry has spin weight zero.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Covered

open Calc Shell Complex
open scoped ComplexConjugate

variable {M N : Lorentz} {E F : Tetrad} {n : ℕ} {x : Vec} {J : Index}
  (h : Covered M N E F n x)
include h

theorem right_transfer (hj : J.length ≤ n) (i : Slot) :
    right (curvatureWord (modes J) N F) (correctionWord (modes J) N F) i (changeChart x) =
      conj (changePhase x) * (wordSign J * dyadPhase (changePhase x) i.castSucc) *
        right (curvatureWord (modes J) M E) (correctionWord (modes J) M E) i x := by
  obtain ⟨hw,hp⟩ := h.words_transfer J hj
  have ht : conj (changePhase x) * (wordSign J * dyadPhase (changePhase x) i.castSucc) =
      wordSign J * dyadPhase (changePhase x) i.succ := by
    rw [dyadPhase_succ (changePhase_norm h.point)]
    ring
  rw [right,right,ht,hw,hp,mul_sub]
  by_cases hi : i = 1
  · simp [hi,dyadPhase]
  · simp [hi]

theorem word_transfer (hj : J.length ≤ n) (C : Cutoff) :
    wordCurrent (modes J) C N F (changeChart x) =
      D (wordCurrent (modes J) C M E x) changeChart x := by
  have hw := (h.words_transfer J hj).1
  have hq := changePhase_norm h.point
  have hk : C.weights (coord 0) (coord 1) (changeChart x) =
      C.weights (coord 0) (coord 1) x := by
    change (fun i => changeChart x 1 * C.F (changeChart x 0 / changeChart x 1) i) = _
    rw [change_u,change_v]
    rfl
  unfold wordCurrent weighted
  rw [D,hk,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  apply congrArg fun z => C.weights (coord 0) (coord 1) x i • z
  exact h.overlap.pair_current
    (show normSq (wordSign J * dyadPhase (changePhase x) i.castSucc) = 1 by
      rw [map_mul,wordSign_norm,dyadPhase_norm hq,one_mul])
    (hw i.castSucc) (h.right_transfer hj i)

theorem hierarchy_transfer (C : Cutoff) :
    hierarchy n C N F (changeChart x) = D (hierarchy n C M E x) changeChart x := by
  unfold hierarchy D
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ hi => h.word_transfer ((mem_through _ _).mp hi) C

theorem norm_transfer (hj : J.length ≤ n) (i : Fin 5) :
    normSq (curvatureWord (modes J) N F (changeChart x) i) =
      normSq (curvatureWord (modes J) M E x i) := by
  rw [(h.words_transfer J hj).1,map_mul,map_mul,wordSign_norm,
    dyadPhase_norm (changePhase_norm h.point),one_mul,one_mul]

theorem corrected_norm_transfer (hj : J.length ≤ n) :
    normSq (curvatureWord (modes J) N F (changeChart x) 2 -
      correctionWord (modes J) N F (changeChart x)) =
      normSq (curvatureWord (modes J) M E x 2 - correctionWord (modes J) M E x) := by
  obtain ⟨hw,hp⟩ := h.words_transfer J hj
  rw [hw,hp,show dyadPhase (changePhase x) 2 = 1 from rfl,mul_one,← mul_sub,map_mul,
    wordSign_norm,one_mul]

theorem density_transfer :
    hierarchyDensity n N F (changeChart x) = hierarchyDensity n M E x := by
  apply Finset.sum_congr rfl
  intro J hj
  simp only [wordDensity,Shell.density,change_u,change_v,h.norm_transfer ((mem_through _ _).mp hj)]

theorem null_transfer :
    vHierarchy n N F (changeChart x) = vHierarchy n M E x ∧
    uHierarchy n N F (changeChart x) = uHierarchy n M E x := by
  constructor
  · apply Finset.sum_congr rfl
    intro J hj
    simp only [vDensity,change_u,change_v,h.norm_transfer ((mem_through _ _).mp hj)]
  · apply Finset.sum_congr rfl
    intro J hj
    have hl := (mem_through _ _).mp hj
    simp only [uDensity,h.norm_transfer hl,h.corrected_norm_transfer hl]

end Vacuum.Geometry.Spin.Spherical.Round.Covered
