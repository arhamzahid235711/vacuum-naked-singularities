module

public import Vacuum.Repair.SpatialPositive

/-!
# Local smoothness of the triangular first-order variables for every positive symbol
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

namespace Tri

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Tensor} {x : X}

structure Smooth (A : X → Tensor) (x : X) : Prop where
  component : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x
  good : Good (A x)

namespace Smooth

variable (h : Smooth A x)
include h

lemma sa : ContDiffAt ℝ ∞ (a ∘ A) x := (h.component 0 0).sqrt h.good.first.ne'
lemma sb : ContDiffAt ℝ ∞ (b ∘ A) x := (h.component 0 1).div h.sa h.good.a_pos.ne'
lemma sc : ContDiffAt ℝ ∞ (c ∘ A) x := (h.component 0 2).div h.sa h.good.a_pos.ne'
lemma s₂ : ContDiffAt ℝ ∞ (second ∘ A) x := (h.component 1 1).sub (h.sb.pow 2)
lemma sd : ContDiffAt ℝ ∞ (d ∘ A) x := h.s₂.sqrt h.good.pos₂.ne'
lemma se : ContDiffAt ℝ ∞ (e ∘ A) x :=
  ((h.component 1 2).sub (h.sb.mul h.sc)).div h.sd h.good.d_pos.ne'
lemma s₃ : ContDiffAt ℝ ∞ (third ∘ A) x :=
  ((h.component 2 2).sub (h.sc.pow 2)).sub (h.se.pow 2)
lemma sf : ContDiffAt ℝ ∞ (f ∘ A) x := h.s₃.sqrt h.good.pos₃.ne'

lemma neighborhood (hs : ∀ᶠ y in 𝓝 x, Symmetric (A y)) :
    ∀ᶠ y in 𝓝 x, Good (A y) := by
  filter_upwards [hs,(h.component 0 0).continuousAt.eventually (lt_mem_nhds h.good.first),
    h.s₂.continuousAt.eventually (lt_mem_nhds h.good.pos₂),
    h.s₃.continuousAt.eventually (lt_mem_nhds h.good.pos₃)] with y hy hp hq hr
  exact ⟨hy,hp,hq,hr⟩

lemma frame_reg (i j : Index) : ContDiffAt ℝ ∞ (fun y => frame (A y) i j) x := by
  fin_cases i <;> fin_cases j
  · exact h.sa
  · exact h.sb
  · exact h.sc
  · exact contDiffAt_const
  · exact h.sd
  · exact h.se
  · exact contDiffAt_const
  · exact contDiffAt_const
  exact h.sf

lemma dual_reg (i j : Index) : ContDiffAt ℝ ∞ (fun y => dual (A y) i j) x := by
  have ha := h.good.a_pos.ne'
  have hd := h.good.d_pos.ne'
  have hf := h.good.f_pos.ne'
  fin_cases i <;> fin_cases j
  · exact h.sa.inv ha
  · exact h.sb.neg.div (h.sa.mul h.sd) (mul_ne_zero ha hd)
  · exact ((h.sb.mul h.se).sub (h.sc.mul h.sd)).div ((h.sa.mul h.sd).mul h.sf)
      (mul_ne_zero (mul_ne_zero ha hd) hf)
  · exact contDiffAt_const
  · exact h.sd.inv hd
  · exact h.se.neg.div (h.sd.mul h.sf) (mul_ne_zero hd hf)
  · exact contDiffAt_const
  · exact contDiffAt_const
  exact h.sf.inv hf

end Smooth

end Tri
end LocalWave
end Vacuum.Repair
