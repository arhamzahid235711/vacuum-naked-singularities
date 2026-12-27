module

public import Vacuum.Repair.Gate

/-!
# Fixed annular coordinates and removal of the singular centre
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

def annulus : Set Space := {z | 1/2 < ‖z‖ ∧ ‖z‖ < 2}

def rescale (r b : ℝ) (f : Scalar) := dilate r (r^b) f

/-- A scaled Cartesian derivative norm. One spare ordinary derivative suffices. -/
def ScaledInput (m : ℕ) (b L ε : ℝ) (f : Scalar) : Prop :=
  ∀ r, 0 < r → r < 2*L → ∀ z ∈ annulus, Pointwise m 0 1 ε z (rescale r b f)

structure Raw (m : ℕ) (L ε : ℝ) (D : Data) : Prop where
  size : 0 ≤ ε
  outer : 0 < L
  vacuum : ∀ x, 0 < ‖x‖ → ‖x‖ < 4*L → D.VacuumAt x
  g : ∀ i j, ScaledInput (m+3) 0 L ε ((D-Data.flat).met i j)
  K : ∀ i j, ScaledInput (m+2) 1 L ε (D.curv i j)

def window (a L : ℝ) : Scalar := (1 - gate a) * gate (3/2*L)

def windowCost (m : ℕ) : ℝ := 2^m * (1+gateCost m) * gateCost m

def fillCost (m : ℕ) (b : ℝ) : ℝ := 2^m * windowCost m * 2^(b+(m:ℝ))

lemma windowCost_pos (m : ℕ) : 0 < windowCost m := by
  have h := gateCost_pos m
  unfold windowCost
  positivity

lemma fillCost_pos (m : ℕ) (b : ℝ) : 0 < fillCost m b := by
  have h := windowCost_pos m
  unfold fillCost
  positivity

variable {m : ℕ} {a L b ε : ℝ} {f : Scalar} {x : Space}

lemma window_compact (hL : 0 < L) : HasCompactSupport (window a L) :=
  (gate_compact (by positivity : 0 < 3/2*L)).mul_left

lemma window_core (ha : 0 < a) (L : ℝ) (hx : ‖x‖ ≤ a) : window a L x = 0 := by
  simp [window, gate_inside ha hx]

lemma window_outer (hL : 0 < L) (a : ℝ) (hx : 15/8*L ≤ ‖x‖) : window a L x = 0 := by
  simp [window, gate_outside (s := 3/2*L) (x := x) (by positivity) (by linarith)]

lemma window_middle (ha : 0 < a) (hL : 0 < L) (hx : 5/4*a ≤ ‖x‖)
    (hy : ‖x‖ ≤ 3/2*L) : window a L x = 1 := by
  simp [window, gate_outside ha hx, gate_inside (by positivity) hy]

lemma window_core_near (ha : 0 < a) (L : ℝ) (hx : ‖x‖ < a) :
    window a L =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact window_core ha L (le_of_lt hy)

lemma window_outer_near (hL : 0 < L) (a : ℝ) (hx : 15/8*L < ‖x‖) :
    window a L =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact window_outer hL a (le_of_lt hy)

lemma window_middle_near (ha : 0 < a) (hL : 0 < L) (hx : 5/4*a < ‖x‖)
    (hy : ‖x‖ < 3/2*L) : window a L =ᶠ[𝓝 x] 1 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hy)] with y hh hh'
  exact window_middle ha hL (le_of_lt hh) (le_of_lt hh')

lemma window_pointwise (m : ℕ) (ha : 0 < a) (hL : a ≤ L) (x : Space) :
    Pointwise m 0 (radius a x) (windowCost m) x (window a L) := by
  have hr := radius_pos ha x
  have hi := Pointwise.const m hr x 1
  rw [abs_one] at hi
  have hh := (hi.sub (gate_pointwise m ha le_rfl x)).mul hr
    (gate_pointwise m ha (show a ≤ 3/2*L by linarith) x)
  rwa [zero_add] at hh

lemma ScaledInput.annular (h : ScaledInput m b L ε f) (ha : 0 < a)
    (hb : 0 ≤ b) (hx : a ≤ ‖x‖) (hy : ‖x‖ < 2*L) :
    Pointwise m b (radius a x) (ε*2^(b+(m:ℝ))) x f := by
  have hp := ha.trans_le hx
  have hz : ‖x‖⁻¹ • x ∈ annulus := by
    simp only [annulus, mem_ofPred_eq, inverse_norm hp, div_self hp.ne']
    norm_num
  have hh := (h ‖x‖ hp hy _ hz).undilate hp
  exact hh.changeScale hp (radius_pos ha x) (by norm_num : (1:ℝ) ≤ 2)
    (by unfold radius; linarith) hb

theorem ScaledInput.filled (h : ScaledInput m b L ε f) (ha : 0 < a)
    (hL : a ≤ L) (hb : 0 ≤ b) (hε : 0 ≤ ε) (x : Space) :
    Pointwise m b (radius a x) (fillCost m b*ε) x (window a L*f) := by
  have hL' := ha.trans_le hL
  have hr := radius_pos ha x
  have he := (Pointwise.zero m b _ x).mono hr (mul_nonneg (fillCost_pos m b).le hε)
  by_cases hx : ‖x‖ < a
  · apply he.congr
    filter_upwards [window_core_near ha L hx] with y hy
    simp [hy]
  by_cases hy : 15/8*L < ‖x‖
  · apply he.congr
    filter_upwards [window_outer_near hL' a hy] with y hh
    simp [hh]
  have hh := (window_pointwise m ha hL x).mul hr
    (h.annular ha hb (le_of_not_gt hx) (by linarith))
  rw [zero_add] at hh
  exact hh.mono hr (le_of_eq (by unfold fillCost; ring))

end Vacuum.Repair
