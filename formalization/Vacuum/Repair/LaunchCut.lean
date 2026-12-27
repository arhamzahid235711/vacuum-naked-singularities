module

public import Vacuum.Repair.InitializedMetric

/-!
# Compact preparation using only local smoothness and local derivative bounds
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def AtMost (m : ℕ) (e : ℝ) (x : Space) (f : Scalar) : Prop :=
  ∀ w : Word, w.length ≤ m → |jet w f x| ≤ e

variable {f g : Scalar} {R e d : ℝ} {m : ℕ} {x : Space}

lemma AtMost.diff (h : AtMost (m+1) e x f) (i : Index) :
    AtMost m e x (Vacuum.Repair.diff i f) := by
  intro w hw
  have he := h (w++[i]) (by simpa)
  rw [jet_append] at he
  exact he

lemma AtMost.drop (h : AtMost (m+1) e x f) : AtMost m e x f :=
  fun w hw => h w (hw.trans (Nat.le_succ _))

lemma AtMost.product (w : Word) (h : AtMost w.length d x g) (k : AtMost w.length e x f)
    (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f x) :
    |jet w (g*f) x| ≤ 2^w.length * d * e := by
  induction w using List.reverseRecOn generalizing f g with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul,jet_nil,Pi.mul_apply,abs_mul]
    have hd : |g x| ≤ d := h [] le_rfl
    exact mul_le_mul hd (k [] le_rfl) (abs_nonneg _) ((abs_nonneg _).trans hd)
  | append_singleton w i ih =>
    rw [List.length_append,List.length_singleton] at h k
    have hl := ih (h.diff i) k.drop
      ((hg.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const) hf
    have hr := ih h.drop (k.diff i) hg
      ((hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)
    rw [jet_mul_last_at (contDiffAt_infty.mp hg (w.length+1))
      (contDiffAt_infty.mp hf (w.length+1)) w i le_rfl,List.length_append,List.length_singleton]
    apply (abs_add_le ..).trans
    rw [pow_succ]
    linarith

structure LocalData (m : ℕ) (R e : ℝ) (A : Data) : Prop where
  smooth : ∀ x, ‖x‖ ≤ 5/4*R → ∀ i, ContDiffAt ℝ ∞ (sample A i) x
  bound : ∀ x, ‖x‖ ≤ 5/4*R → ∀ i, AtMost m e x (sample A i)

def cut (R : ℝ) (A : Data) : Samples := fun i => gate R * sample A i
def cutPrice (m : ℕ) (R : ℝ) := 2^m * jetPeak (gate R) m

lemma cutPrice_pos (m : ℕ) (R : ℝ) : 0 < cutPrice m R :=
  mul_pos (by positivity) (jetPeak_pos ..)

variable {A B : Data}

lemma cut_eq (hr : 0 < R) (A : Data) (x : Space) (hx : x ∈ ball 0 R) (i : Block) :
    cut R A i x = sample A i x := by
  simp [cut,gate_inside hr (show ‖x‖ ≤ R by simpa using (mem_ball.mp hx).le)]

lemma cut_jet (hr : 0 < R) (A : Data) (hx : ‖x‖ < R) (i : Block) (w : Word) :
    jet w (cut R A i) x = jet w (sample A i) x :=
  (jet_local ((isOpen_ball.eventually_mem (show x ∈ ball 0 R by simpa)).mono
    (show ∀ y ∈ ball 0 R, cut R A i y = sample A i y from
      fun y hy => cut_eq hr A y hy i)) w).eq_of_nhds

lemma LocalData.small (hr : 0 < R) (he : 0 ≤ e) (h : LocalData m R e A) :
    SmallSlice m (2*R) (cutPrice m R * e) (cut R A) := by
  have hout (i : Block) (x : Space) (hx : 5/4*R < ‖x‖) : cut R A i =ᶠ[𝓝 x] 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    simp [cut,gate_outside hr hy.le]
  refine ⟨⟨?_,fun i x hx => (hout i x (by linarith)).eq_of_nhds⟩,?_⟩
  · intro i
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases le_or_gt ‖x‖ (5/4*R) with hx|hx
    · exact (gate_smooth R).contDiffAt.mul (h.smooth x hx i)
    exact contDiffAt_const.congr_of_eventuallyEq (hout i x hx)
  intro i w hw x
  rcases le_or_gt ‖x‖ (5/4*R) with hx|hx
  · have hg : AtMost w.length (jetPeak (gate R) m) x (gate R) :=
      fun v hv => jetPeak_bound (contDiff_infty.mp (gate_smooth R) m) (gate_compact hr)
        v (hv.trans hw) x
    have hf : AtMost w.length e x (sample A i) :=
      fun v hv => h.bound x hx i v (hv.trans hw)
    exact (AtMost.product w hg hf (gate_smooth R).contDiffAt (h.smooth x hx i)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hw) (jetPeak_pos ..).le) he)
  rw [(jet_local (hout i x hx) w).eq_of_nhds,jet_zero,Pi.zero_apply,abs_zero]
  exact mul_nonneg (cutPrice_pos ..).le he

end Einstein
end Vacuum.Repair
