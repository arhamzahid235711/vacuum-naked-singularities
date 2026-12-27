module

public import Vacuum.Geometry.FrontTransport
public import Vacuum.Geometry.SpinCorrected
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The compensated angular gradient in G6. In this computation Lθ is
replaced by its Raychaudhuri expression only after the remaining
direction of differentiation has been shown to lie in the front.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

variable (M : Lorentz) (E : Tetrad)

/-- The compensated 1-form H=dθ+θ h on the screen. -/
def compensated (i : Slot) (x : Vec) : ℝ :=
  D (E i x) (trL M E) x + trL M E x * boost M E i x

def shearBoost (i : Slot) (x : Vec) : ℝ :=
  rot M E i 1 2 x * boost M E 2 x + rot M E i 1 3 x * boost M E 3 x -
    trL M E x / 2 * boost M E i x

variable {M E} {x : Vec} {i : Slot}

theorem FrameTwo.rot_regular (h : FrameTwo M E x)
    (h₃ : ContDiffAt ℝ 3 M.g x) (hr : ∀ j, ContDiffAt ℝ 3 (E j) x)
    (a b c : Slot) : ContDiffAt ℝ 2 (rot M E a b c) x := by
  have hc := M.Γ_regular h.here.inside (n:=2) (by norm_num; exact h₃)
  have hd := (hr b).fderiv_right (m:=2) (by norm_num)
  unfold rot connection Lorentz.cov
  simp only [id_eq,D_id]
  exact ((M.regular x h.here.inside).clm_apply
    ((hd.clm_apply (h.regular a)).add
      ((hc.clm_apply (h.regular a)).clm_apply (h.regular b)))).clm_apply (h.regular c)

theorem FrameTwo.trace_regular (h : FrameTwo M E x)
    (h₃ : ContDiffAt ℝ 3 M.g x) (hr : ∀ j, ContDiffAt ℝ 3 (E j) x) :
    ContDiffAt ℝ 2 (trL M E) x :=
  (h.rot_regular h₃ hr 2 1 2).add (h.rot_regular h₃ hr 3 1 3)

theorem FrameTwo.trace_diff (h : FrameTwo M E x) :
    DifferentiableAt ℝ (trL M E) x :=
  (h.rot_diff 2 1 2).fun_add (h.rot_diff 3 1 3)

theorem FrameTwo.boost_diff (h : FrameTwo M E x) (a : Slot) :
    DifferentiableAt ℝ (boost M E a) x :=
  div_diff (h.rot_diff a 0 1).neg 2

theorem FrameTwo.kappa_diff (h : FrameTwo M E x) :
    DifferentiableAt ℝ (kappa M E) x := (h.boost_diff 1).neg

theorem FrameTwo.shearSquare_diff (h : FrameTwo M E x) :
    DifferentiableAt ℝ (shearSquare M E) x := by
  have h₁ := (h.rot_diff 2 1 2).fun_sub (h.rot_diff 3 1 3)
  have h₂ := (h.rot_diff 2 1 3).fun_add (h.rot_diff 3 1 2)
  unfold shearSquare
  simp only [pow_two]
  exact (div_diff (h₁.fun_mul h₁) 2).fun_add (div_diff (h₂.fun_mul h₂) 2)

theorem field_diff {f : Vec → ℝ} {X : Vec → Vec} (hf : ContDiffAt ℝ 2 f x)
    (hX : DifferentiableAt ℝ X x) :
    DifferentiableAt ℝ (fun y => D (X y) f y) x :=
  ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply hX

theorem FrontAt.eL_trace (h : FrontAt M E x) (hv : M.IsVacuum) (hi : i ≠ 0)
    (ht : ContDiffAt ℝ 2 (trL M E) x) :
    D (E i x) (fun y => D (E 1 y) (trL M E) y) x =
      D (E i x) (kappa M E) x * trL M E x +
      (kappa M E x - trL M E x) * D (E i x) (trL M E) x -
      D (E i x) (shearSquare M E) x := by
  have ht' := h.trace_diff
  have hk := h.kappa_diff
  have ha := hk.fun_mul ht'
  have hb := div_diff (ht'.fun_mul ht') 2
  have hc := h.shearSquare_diff
  have he := D_front_congr h.front (h.tangent hi) (field_diff ht (h.diff 1))
    ((ha.fun_sub hb).fun_sub hc)
    (h.front_near.mono fun _ hy h0 => by simpa only [pow_two] using (hy h0).L_trace hv)
  rw [he,D_sub _ (ha.fun_sub hb) hc,D_sub _ ha hb,D_div (ht'.fun_mul ht'),
    D_product hk ht',D_product ht' ht']
  ring

theorem FrontAt.Le_trace (h : FrontAt M E x) (hv : M.IsVacuum) (hi : i ≠ 0)
    (ht : ContDiffAt ℝ 2 (trL M E) x) :
    D (E 1 x) (fun y => D (E i y) (trL M E) y) x =
      D (E i x) (kappa M E) x * trL M E x +
      (kappa M E x - trL M E x) * D (E i x) (trL M E) x -
      D (E i x) (shearSquare M E) x +
      (rot M E 1 i 2 x - rot M E i 1 2 x) * D (E 2 x) (trL M E) x +
      (rot M E 1 i 3 x - rot M E i 1 3 x) * D (E 3 x) (trL M E) x := by
  have e := br_apply ht (h.diff 1) (h.diff i)
  rw [h.eL_trace hv hi ht,h.br_L hi] at e
  simp only [D,map_add,map_smul,smul_eq_mul] at e ⊢
  linear_combination e

/-- The exact cancellation of dκ in G6. -/
theorem FrontAt.L_compensated (h : FrontAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) (hr : ∀ j, ContDiffAt ℝ 3 (E j) x)
    (hi : Horizontal i) :
    projectedOne M E x 1 (compensated M E) i =
      (kappa M E x - trL M E x) * compensated M E i x -
      (rot M E i 1 2 x * compensated M E 2 x + rot M E i 1 3 x * compensated M E 3 x) -
      D (E i x) (shearSquare M E) x - trL M E x * shearBoost M E i x -
      shearSquare M E x * boost M E i x -
      trL M E x * components M E x 1 i 1 0 / 2 := by
  have hu : i ≠ 0 := by rcases hi with rfl|rfl <;> decide
  have ht := h.trace_regular h₃ hr
  have e := h.L_boost hu
  unfold projectedOne at e
  unfold projectedOne compensated shearBoost
  rw [D_add _ (field_diff ht (h.diff i)) (h.trace_diff.fun_mul (h.boost_diff i)),
    D_product h.trace_diff (h.boost_diff i),h.Le_trace hv hu ht,h.L_trace hv]
  linear_combination trL M E x * e

end Vacuum.Geometry.Spin
