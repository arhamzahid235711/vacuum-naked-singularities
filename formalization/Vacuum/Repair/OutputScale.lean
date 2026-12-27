module

public import Vacuum.Repair.LocalHolder

/-!
# Rescaled control of the jump on eccentric annuli and on the core ball
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m : ℕ} {a b d r K α j : ℝ} {s : Set Space} {f : Scalar}

lemma rescale_jump (h : Weighted m α (d+b) a K f)
    (ha : 0 < a) (hr : 0 < r) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hα : 0 < α) (hα' : α < 1)
    (w : Word) (hw : w.length ≤ m) (x : Space) (hx : r ≤ 2 * radius a (r • x))
    (y : Space) (hxy : ‖x-y‖ ≤ 1/16) :
    |jet w (rescale r b f) x - jet w (rescale r b f) y| ≤
      scaleCost m d b * K * r^(-d) * ‖x-y‖^α := by
  have hle : (w.length:ℝ) ≤ m := by exact_mod_cast hw
  have hh := scalar_factor ha hr hx hd hb (by positivity : 0 ≤ (w.length:ℝ)+α)
    (by linarith : (w.length:ℝ)+α ≤ m+1)
  have he : ‖r • x - r • y‖ = r*‖x-y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,abs_of_pos hr]
  have hj := h.holder w hw (r • x) (r • y) (by rw [he]; nlinarith)
  rw [he,Real.mul_rpow hr.le (norm_nonneg _)] at hj
  rw [rescale,jet_dilate h.regular _ _ _ hw]
  simp only [dilate]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < r^b*r^w.length),
    ← Real.rpow_natCast,← Real.rpow_add hr]
  apply (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ r^(b+(w.length:ℝ)))).trans
  have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh h.nonneg)
    (by positivity : 0 ≤ ‖x-y‖^α)
  rw [← add_assoc b, Real.rpow_add hr (b+w.length) α,← add_assoc (d+b)] at he'
  exact le_trans (le_of_eq (by ring)) (he'.trans (le_of_eq (by ring)))

theorem Weighted.rescaled (h : Weighted m α (d+b) a K f)
    (ha : 0 < a) (hr : 0 < r) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hα : 0 < α) (hα' : α < 1) (hs : ∀ x ∈ s, r ≤ 2 * radius a (r • x)) :
    HolderOn m α (32*(scaleCost m d b * K * r^(-d))) s (rescale r b f) := by
  have hK := h.nonneg
  have hp : 0 < scaleCost m d b := by unfold scaleCost; positivity
  refine HolderOn.near hα hα' (by positivity) (fun x _ =>
    (dilate_smooth h.regular r (r^b)).contDiffAt) ?_ ?_
  · exact fun w hw x hx => rescale_bound h ha hr hd hb w hw x (hs x hx)
  exact fun w hw x hx y _ => rescale_jump h ha hr hd hb hα hα' w hw x (hs x hx) y

def rescaleCost (m : ℕ) (d : ℝ) := 32 * scaleCost (m+2) d 0

lemma rescaleCost_pos (m : ℕ) (d : ℝ) : 0 < rescaleCost m d := by
  unfold rescaleCost scaleCost
  positivity

structure ScaledPair (m : ℕ) (α K r : ℝ) (s : Set Space) (P : Data) : Prop where
  g : ∀ i j, HolderOn (m+2) α K s (dilate r 1 (P.met i j))
  K : ∀ i j, HolderOn (m+1) α K s (dilate r r (P.curv i j))

variable {P Q : Data}

theorem Data.Bound.rescaled (h : Data.Bound m α d a K P)
    (ha : 0 < a) (hr : 0 < r) (hd : 0 ≤ d) (hα : 0 < α) (hα' : α < 1)
    (hs : ∀ x ∈ s, r ≤ 2 * radius a (r • x)) :
    ScaledPair m α (rescaleCost m d * K * r^(-d)) r s P := by
  have he : rescaleCost m d = 32 * scaleCost (m+1) d 1 := by
    unfold rescaleCost scaleCost
    push_cast
    ring_nf
  constructor <;> intro i j
  · have hh : Weighted (m+2) α (d+0) a K (P.met i j) := by rw [add_zero]; exact h.g i j
    have hh' := hh.rescaled ha hr hd le_rfl hα hα' hs
    simpa only [rescale,rescaleCost,Real.rpow_zero,mul_assoc] using hh'
  rw [he]
  have hh := (h.K i j).rescaled ha hr hd zero_le_one hα hα' hs
  simpa only [rescale,Real.rpow_one,mul_assoc] using hh

lemma ScaledPair.mono {L : ℝ} (h : ScaledPair m α K r s P) (hl : K ≤ L) :
    ScaledPair m α L r s P :=
  ⟨fun i j => (h.g i j).mono hl, fun i j => (h.K i j).mono hl⟩

lemma dilate_congr {x : Space} {g : Scalar} (h : f =ᶠ[𝓝 (r • x)] g) (c : ℝ) :
    dilate r c f =ᶠ[𝓝 x] dilate r c g := by
  have ht : Tendsto (fun y : Space => r • y) (𝓝 x) (𝓝 (r • x)) :=
    (continuous_const_smul r).continuousAt
  filter_upwards [ht.eventually h] with y hy
  exact congrArg (c * ·) hy

lemma ScaledPair.congr (h : ScaledPair m α K r s P) (he : ∀ x ∈ s, Q.EqNear P (r • x)) :
    ScaledPair m α K r s Q :=
  ⟨fun i j => (h.g i j).congr fun x hx => dilate_congr ((he x hx).g i j) _,
   fun i j => (h.K i j).congr fun x hx => dilate_congr ((he x hx).K i j) _⟩

end Vacuum.Repair
