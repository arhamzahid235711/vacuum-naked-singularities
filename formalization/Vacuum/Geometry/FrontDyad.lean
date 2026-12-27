module

public import Vacuum.Geometry.FrontCompensated
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Tensoriality of the actual compensated variable. A derivative
of the dyad phase never enters: the differentiated quantity is the
trace scalar and both boost arguments are fixed normals. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.TransitionAt

open Filter Complex
open scoped Topology

variable {M N : Lorentz} {E F : Tetrad} {Φ : Vec → Vec} {q : Vec → ℂ}
    {x : Vec} (h : TransitionAt M N E F Φ q x)

include h

theorem traceL : trL N F (Φ x) = trL M E x := by
  have he := congrArg Complex.re (h.scalar (a:=1) (.inr rfl))
  simp only [shapeScalar] at he
  unfold trL
  linarith only [he]

theorem boost_switch : boostPair N F (Φ x) = q x * boostPair M E x := by
  obtain ⟨_,h₁,h₂⟩ := h.turn.self_of_nhds
  have hL := h.normal.self_of_nhds 1 (.inr rfl)
  unfold boostPair boost
  rw [h.entry (.inl rfl) 2 1 _ _ h₁ hL,h.entry (.inl rfl) 3 1 _ _ h₂ hL]
  apply Complex.ext <;>
    simp only [rotated₁,rotated₂,rot,connection,Lorentz.cov,id_eq,D,
      map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,
      mul_re,mul_im] <;> ring

end Vacuum.Geometry.Spin.TransitionAt

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Set Filter Complex
open scoped Topology

variable {M N : Lorentz} {E L : Tetrad} {x : Vec} {v : ℝ} {n : ℕ}

theorem shared_gradient (h : TransitionAt M N E L changeChart changePhase x)
    (he : FrameTwo M E x) (hl : FrameTwo N L (changeChart x)) :
    gradient N L (changeChart x) = changePhase x * gradient M E x := by
  have hc : trL N L ∘ changeChart =ᶠ[𝓝 x] trL M E :=
    (transition_near h he hl).mono fun _ hy => hy.traceL
  have hh (i : Slot) (u : Vec) (hi : L i (changeChart x) = D u changeChart x) :
      D (L i (changeChart x)) (trL N L) (changeChart x) = D u (trL M E) x := by
    rw [hi,← D_comp u hl.trace_diff h.isometry.diff]
    exact D_congr hc u
  obtain ⟨_,h₁,h₂⟩ := h.turn.self_of_nhds
  have hp := congrArg re h.boost_switch
  have hq := congrArg im h.boost_switch
  simp only [boostPair,mul_re,mul_im] at hp hq
  unfold gradient compensated
  rw [hh _ _ h₁,hh _ _ h₂,h.traceL,hp,hq]
  apply Complex.ext <;>
    simp only [rotated₁,rotated₂,D,map_add,map_sub,map_smul,smul_eq_mul,mul_re,mul_im] <;> ring

theorem shared_fields (h : ∀ v ∈ doubled, Atlas M N E L n 0 v) :
    Shared 0 (expansion M E) (expansion N L) ∧ Shared 2 (shear M E) (shear N L) ∧
    Shared 1 (gradient M E) (gradient N L) := by
  have ht (v : ℝ) (hv : v ∈ doubled) (z : Point) (hz : z ∈ punctured) :
      trL N L (place 0 v (invert z)) = trL M E (place 0 v z) ∧
      shear N L (place 0 v (invert z)) = unit z ^ 2 * shear M E (place 0 v z) ∧
      gradient N L (place 0 v (invert z)) = unit z * gradient M E (place 0 v z) := by
    have ha := h _ hv
    have hh := ha.transition _ hz
    have hu : FrameTwo N L (changeChart (place 0 v z)) := by
      rw [transition]; exact (ha.regular₂ _).toFrameTwo
    have he := shared_gradient hh (ha.regular₁ _).toFrameTwo hu
    have hf := hh.shear (.inr rfl)
    have hg := hh.traceL
    simp only [transition,changePhase,angle_place] at he hf hg
    exact ⟨hg,hf,he⟩
  refine ⟨?_,fun _ hv _ hz => (ht _ hv _ hz).2.1,?_⟩
  · intro v hv z hz
    simp only [Function.comp_apply,expansion,(ht v hv z hz).1,pow_zero,one_mul]
    rfl
  · intro v hv z hz
    rw [pow_one]
    exact (ht v hv z hz).2.2

end Vacuum.Geometry.Spin.Spherical.Round.Front
