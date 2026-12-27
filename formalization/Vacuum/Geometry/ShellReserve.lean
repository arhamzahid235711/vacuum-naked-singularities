module

public import Vacuum.Geometry.HierarchyCausal
public import Vacuum.Geometry.ShellGauss
import Mathlib.Tactic.Linarith

/-!
Qualitative derivative reserve for signed boxes, now including points
on u=0. These bounds are order statements. Their numerical sizes do
not enter the uniform current estimate.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set Shell
open scoped Topology

structure Reserve (M : Lorentz) (E : Tetrad) (n : ℕ) (x : Vec) : Prop
    extends FrameTwo M E x where
  patch_mem : x ∈ patch
  metric : ContDiffAt ℝ (↑(n+3:ℕ)) M.g x
  tetrad : ∀ i, ContDiffAt ℝ (↑(n+2:ℕ)) (E i) x

structure SmoothBox (M : Lorentz) (E : Tetrad) (n : ℕ) (a b : Vec) : Prop
    extends RegularPatch M E a b where
  high : ∀ x ∈ Icc a b, ContDiffAt ℝ (↑(n+3:ℕ)) M.g x
  frame_high : ∀ x ∈ Icc a b, ∀ i, ContDiffAt ℝ (↑(n+2:ℕ)) (E i) x

variable {M : Lorentz} {E : Tetrad} {x a b : Vec} {n k : ℕ} {J : List Mode}

theorem SmoothBox.reserve (h : SmoothBox M E n a b) (hx : x ∈ Icc a b) : Reserve M E n x := by
  have hm := h.chart x hx
  refine ⟨hm.toFrameTwo,?_,h.high x hx,h.frame_high x hx⟩
  have hv : 0 < x 1 := zero_lt_one.trans_le hm.scale
  have hu := (div_le_iff₀ hv).mp ((le_abs_self _).trans hm.width)
  exact ⟨show 0 < x 1 - x 0 from by linarith,hv⟩

theorem SmoothBox.weaken (h : SmoothBox M E n a b) (hk : k ≤ n) : SmoothBox M E k a b :=
  ⟨h.toRegularPatch,fun y hy => (h.high y hy).of_le (Nat.cast_le.mpr (by omega)),
    fun y hy i => (h.frame_high y hy i).of_le (Nat.cast_le.mpr (by omega))⟩

namespace Reserve

theorem germ (h : Reserve M E n x) : ∀ᶠ y in 𝓝 x, Reserve M E n y := by
  have he (i : Slot) := (h.tetrad i).eventually (Inputs.finite _)
  filter_upwards [Lie.frame_near h.toFrameTwo,patch_open.eventually_mem h.patch_mem,
    h.metric.eventually (Inputs.finite _),eventually_all.mpr he] with y hy hp hg ht
  exact ⟨hy,hp,hg,ht⟩

theorem weaken (h : Reserve M E n x) (hk : k ≤ n) : Reserve M E k x :=
  ⟨h.toFrameTwo,h.patch_mem,h.metric.of_le (Nat.cast_le.mpr (by omega)),
    fun i => (h.tetrad i).of_le (Nat.cast_le.mpr (by omega))⟩

theorem W_reg (h : Reserve M E n x) : ContDiffAt ℝ (↑(n+1:ℕ)) (W M E) x := by
  refine contDiffAt_pi.mpr (W_regular h.here.inside ?_
    (fun i => (h.tetrad i).of_le (Nat.cast_le.mpr (by omega))))
  rw [← Nat.cast_succ,← Nat.cast_succ]
  exact h.metric

theorem P_reg (h : Reserve M E n x) : ContDiffAt ℝ (↑(n+1:ℕ)) (correction M E) x := by
  refine correction_regular h.here.inside ?_ ?_
  · rw [← Nat.cast_succ]
    exact h.metric.of_le (Nat.cast_le.mpr (by omega))
  · rw [← Nat.cast_succ]
    exact h.tetrad

theorem curvature (h : Reserve M E J.length x) :
    ContDiffAt ℝ 1 (curvatureWord J M E) x := by
  have hs : ∀ g ∈ words J, Lie.Smooth g (1+(words J).length-1) x :=
    fun g hg => ((ready J h.patch_mem.1).smooth g hg).weaken (by omega)
  have hn : ContDiffAt ℝ (↑(1+(words J).length:ℕ)) (W M E) x :=
    h.W_reg.of_le (Nat.cast_le.mpr (by simp [words]; omega))
  simpa only [Nat.cast_one,curvatureWord] using Lie.lifted_reg (words J) 1 hs hn

theorem repair (h : Reserve M E J.length x) :
    ContDiffAt ℝ 1 (correctionWord J M E) x := by
  simpa only [Nat.cast_one,correctionWord] using
    scalar_reg J (n:=1) h.patch_mem h.P_reg (by omega)

theorem right_reg (h : Reserve M E J.length x) (i : Slot) :
    ContDiffAt ℝ 1 (right (curvatureWord J M E) (correctionWord J M E) i) x := by
  unfold right
  have hr := contDiffAt_pi.mp h.curvature i.succ
  by_cases hi : i=1
  · simp only [ite_eq_left hi]
    exact hr.sub h.repair
  · simp only [ite_eq_right hi,sub_zero]
    exact hr

end Reserve
end Vacuum.Geometry.Spin.Spherical.Calc
