module

public import Vacuum.Geometry.DyadTransition
public import Vacuum.Geometry.PairCurrent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Covariance of the Weyl pack and the null pair current in a moving
stereographic dyad, starting with a local isometry of Lorentz charts.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex
open scoped ComplexConjugate

def dyadPhase (q : ℂ) : Pack := ![q^2,q,1,conj q,(conj q)^2]

theorem dyadPhase_norm {q : ℂ} (hq : normSq q = 1) (i : Fin 5) :
    normSq (dyadPhase q i) = 1 := by
  fin_cases i <;> simp [dyadPhase,hq]

theorem dyadPhase_succ {q : ℂ} (hq : normSq q = 1) (i : Fin 4) :
    dyadPhase q i.succ = conj q * dyadPhase q i.castSucc := by
  have he : conj q * q = 1 := by rw [mul_comm,mul_conj,hq,ofReal_one]
  fin_cases i <;> simp [dyadPhase,he,sq,← mul_assoc]

namespace TransitionAt

variable {M N : Lorentz} {E F : Tetrad} {Φ : Vec → Vec} {q : Vec → ℂ} {x : Vec}
  (h : TransitionAt M N E F Φ q x)
include h

theorem dyad_W (hv : M.IsVacuum) (h₃ : ContDiffAt ℝ 3 Φ x) (i : Fin 5) :
    W N F (Φ x) i = dyadPhase (q x) i * W M E x i := by
  obtain ⟨hu,h₁,h₂⟩ := h.turn.self_of_nhds
  rw [normSq_apply] at hu
  have h₀ := h.normal.self_of_nhds 0 (.inl rfl)
  have hL := h.normal.self_of_nhds 1 (.inr rfl)
  have hh (a b c d : Slot) : M.g x (M.R x (E a x) (E b x) (E d x)) (E c x) =
      write (W M E x) a b c d := by
    change components M E x a b c d = _
    rw [h.left.here.table hv]
  have hsub (a b c d : Vec) : M.R x a (b-c) d = M.R x a b d - M.R x a c d := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ c,M.R_add_mid,M.R_smul_mid,neg_one_smul,sub_eq_add_neg]
  have hend (a b c d : Vec) : M.R x a b (c-d) = M.R x a b c - M.R x a b d := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ d,M.R_add_right,M.R_smul_right,neg_one_smul,
      sub_eq_add_neg]
  conv_lhs => rw [W]
  fin_cases i <;> apply Complex.ext <;>
    simp [read,blade,fstSlot,sndSlot,components,h₀,hL,h₁,h₂,h.isometry.lowered_curvature h₃] <;>
    simp [Lorentz.rm,rotated₁,rotated₂,hsub,hend,M.R_add_right,M.R_smul_mid,
      M.R_smul_right,hh,write,code,table,dyadPhase,sq] <;>
    first | ring1 | linear_combination (W M E x 2).im * hu

theorem pair_current {a b c d : Vec → ℂ} {p : ℂ} (hp : normSq p = 1)
    (ha : c (Φ x) = p * a x) (hb : d (Φ x) = conj (q x) * p * b x) :
    pairCurrent F c d (Φ x) = D (pairCurrent E a b x) Φ x := by
  obtain ⟨hu,h₁,h₂⟩ := h.turn.self_of_nhds
  have h₀ := h.normal.self_of_nhds 0 (.inl rfl)
  have hL := h.normal.self_of_nhds 1 (.inr rfl)
  have hc : conj (p * a x) * (conj (q x) * p * b x) =
      conj (q x) * (conj (a x) * b x) := by
    rw [map_mul]
    calc
      _ = (p * conj p) * (conj (q x) * (conj (a x) * b x)) := by ring
      _ = _ := by rw [mul_conj,hp,ofReal_one,one_mul]
  simp only [pairCurrent,ha,hb,h₀,hL,h₁,h₂,side₁,side₂,hc]
  simp only [map_mul,normSq_conj,hu,hp,one_mul]
  unfold D
  rw [← map_smul,← map_smul,← map_smul,← map_smul,← map_add,← map_add,← map_add]
  congr 1
  rw [normSq_apply] at hu
  funext i
  generalize conj (a x) * b x = r
  simp only [rotated₁,rotated₂,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    mul_re,mul_im,conj_re,conj_im]
  linear_combination
    (-2 * r.re * E 2 x i + 2 * r.im * E 3 x i) * hu

end TransitionAt
end Vacuum.Geometry.Spin
