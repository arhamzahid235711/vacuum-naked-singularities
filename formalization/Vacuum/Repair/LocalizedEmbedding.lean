module

public import Vacuum.Repair.ClippedControl

/-!
# Two-derivative compact embedding on smaller concentric balls
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {p x : Space} {b s e K : ℝ} {f : Scalar}

def lipCost (s : ℝ) := embedding (2*s) * (2^2 * jetPeak (gate s) 2)

lemma lipCost_nonneg (s : ℝ) : 0 ≤ lipCost s := by
  have := embedding_nonneg (2*s)
  have := jetPeak_pos (gate s) 2
  unfold lipCost
  positivity

theorem LocalL2.sup (h : LocalL2 2 p b e f) (hs : 0 < s)
    (hx : ‖x-p‖ + 5/4*s ≤ b) :
    |f x| ≤ lipCost s * e := by
  let G := move (-x) (gate s)
  have hg := translated_clip p x b s hs hx 2
  have hh : ContDiff ℝ ∞ (G*f) := hg.mul_smooth h
  have ho : Vanishes (2*s) (move x (G*f)) := by
    intro y hy
    simp [G,move,gate_outside hs (x:=y) (by linarith)]
  have hb (i : Index) :
      L2Bound (2^2 * jetPeak (gate s) 2 * e) (jet [i,i] (move x (G*f))) := by
    rw [move_jet hh]
    exact (clip_control [i,i] hg h).move x
  have he := compact_embedding (by positivity) ho (move_smooth hh x) hb 0
  have h₀ : gate s 0 = 1 := gate_inside hs (by simp [hs.le])
  simpa [lipCost,G,move,h₀,mul_assoc] using he

variable {m : ℕ} {U V : Spacetime} {t : ℝ}

lemma jet_sub_local {f g : Scalar} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (w : Word) :
    jet w (f-g) x = jet w f x - jet w g x := by
  rw [sub_eq_add_neg,jet_add_at (g := -g) (contDiffAt_infty.mp hf w.length)
    (contDiffAt_infty.mp hg.neg w.length) w le_rfl,jet_neg]
  rfl

theorem spatial_from_energy (hu : ∀ y ∈ closedBall p b, SmoothAt U (t,y))
    (hv : ∀ y ∈ closedBall p b, SmoothAt V (t,y)) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hb : ∀ w : Word, w.length ≤ m+2 →
      sectionSquare p b (atTime (piece w U - piece w V) t) ≤ K*e^2)
    (hs : 0 < s) (hx : ‖x-p‖ + 5/4*s ≤ b) (w : Word) (hw : w.length ≤ m) :
    |piece w U (t,x) - piece w V (t,x)| ≤ lipCost s * Real.sqrt K * e := by
  let F := piece w U
  let G := piece w V
  have hF (y) (hy : y ∈ closedBall p b) : ContDiffAt ℝ ∞ (atTime F t) y :=
    smooth_space (smooth_piece (hu y hy) w)
  have hG (y) (hy : y ∈ closedBall p b) : ContDiffAt ℝ ∞ (atTime G t) y :=
    smooth_space (smooth_piece (hv y hy) w)
  have hl : LocalL2 2 p b (Real.sqrt K * e) (atTime F t - atTime G t) := by
    refine ⟨fun y hy => (hF y hy).sub (hG y hy),by positivity,fun v hv => ?_⟩
    rw [mul_pow,Real.sq_sqrt hK]
    apply le_trans _ (hb (v++w) (by simp;omega))
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    dsimp only
    rw [jet_sub_local (hF y hy) (hG y hy)]
    simp only [F,G,atTime,piece,jet_append,Pi.sub_apply]
    rfl
  rw [mul_assoc]
  exact hl.sup hs hx


end Wave
end Vacuum.Repair
