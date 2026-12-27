module

public import Vacuum.Repair.SectionJets

/-!
# Cutting off high spatial jets without extending a local solution
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

structure Clip (m : ℕ) (p : Space) (b K : ℝ) (g : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ g
  nonneg : 0 ≤ K
  outer : ∀ x ∉ closedBall p b, g x = 0
  bound : ∀ w : Word, w.length ≤ m → ∀ x, |jet w g x| ≤ K

structure LocalL2 (m : ℕ) (p : Space) (b e : ℝ) (f : Scalar) : Prop where
  smooth : ∀ x ∈ closedBall p b, ContDiffAt ℝ ∞ f x
  nonneg : 0 ≤ e
  bound : ∀ w : Word, w.length ≤ m → sectionSquare p b (jet w f) ≤ e^2

variable {m n : ℕ} {p x : Space} {b K e : ℝ} {f g : Scalar}

lemma Clip.outer_near (h : Clip m p b K g) (hx : x ∉ closedBall p b) : g =ᶠ[𝓝 x] 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
  exact h.outer y hy

lemma Clip.mul_smooth (h : Clip m p b K g) (k : LocalL2 n p b e f) :
    ContDiff ℝ ∞ (g*f) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ closedBall p b
  · exact h.smooth.contDiffAt.mul (k.smooth y hy)
  exact contDiffAt_const.congr_of_eventuallyEq
    (show g*f =ᶠ[𝓝 y] 0 from (h.outer_near hy).mono fun _ he => by
      rw [Pi.mul_apply,he,Pi.zero_apply,zero_mul])

lemma Clip.mul_diff (h : Clip m p b K g) (k : LocalL2 n p b e f) (i : Index) :
    diff i (g*f) = diff i g * f + g * diff i f := by
  funext y
  by_cases hy : y ∈ closedBall p b
  · exact diff_mul_at (h.smooth.differentiable (by simp) y)
      ((k.smooth y hy).differentiableAt (by simp)) i
  have he : g*f =ᶠ[𝓝 y] 0 := (h.outer_near hy).mono fun _ he => by
    rw [Pi.mul_apply,he,Pi.zero_apply,zero_mul]
  rw [diff,he.fderiv_eq,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,diff,(h.outer_near hy).fderiv_eq,
    h.outer y hy]
  simp

lemma Clip.step (h : Clip m p b K g) (hn : n+1 ≤ m) (i : Index) :
    Clip n p b K (diff i g) := by
  refine ⟨jet_smooth h.smooth [i],h.nonneg,fun y hy => ?_,fun w hw x => ?_⟩
  · rw [diff,(h.outer_near hy).fderiv_eq]
    simp
  exact (jet_append w [i] g ▸ h.bound (w++[i]) (by simp;omega)) x

lemma LocalL2.step (h : LocalL2 m p b e f) (hn : n+1 ≤ m) (i : Index) :
    LocalL2 n p b e (diff i f) := by
  refine ⟨fun x hx => ((h.smooth x hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const,
    h.nonneg,fun w hw => ?_⟩
  have hh := h.bound (w++[i]) (by simp;omega)
  rw [jet_append] at hh
  exact hh

lemma Clip.restrict (h : Clip m p b K g) (hn : n ≤ m) : Clip n p b K g :=
  ⟨h.smooth,h.nonneg,h.outer,fun w hw => h.bound w (hw.trans hn)⟩

lemma LocalL2.restrict (h : LocalL2 m p b e f) (hn : n ≤ m) : LocalL2 n p b e f :=
  ⟨h.smooth,h.nonneg,fun w hw => h.bound w (hw.trans hn)⟩


end Wave
end Vacuum.Repair
