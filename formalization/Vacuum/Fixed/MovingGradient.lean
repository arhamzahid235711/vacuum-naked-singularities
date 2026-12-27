module

public import Vacuum.Fixed.MovingLaplace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The angular derivative term in the chain rule

The estimate uses both inputs at order m+1. The bilinear multiplier
avoids taking a full unweighted height derivative near the poles.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change
open Meridian

variable {k m : ℕ} {u p w : Fields k}
    {f g b c : ℝ → ℝ} {x y : Coeff} {A B : ℝ}

theorem derivative_approx (hm : 4 ≤ m) (hc : ContinuousOn f heights) (hi : Invariant f)
    (hx : Represents (m+1) x f) (hb : ContinuousOn b heights)
    (hd : ∀ t ∈ strip, HasDerivAt f (b t) t) : Approx (partialSeries (m+1) 1 x) b := by
  apply (approx_series (by omega : 2*1+3 ≤ m+1) x).congr_value
  apply strip_dense (series_cont (by omega) _) hb
  exact fun _ ht => (hx.derivative (by omega) hc hi _ ht).unique (hd _ ht)

theorem approx_gradient (h : Approx (partialSeries (m+1) 1 x) b)
    (j : Approx (partialSeries (m+1) 1 y) c) :
    Approx (expansion grad (m+1) (m+1) x y) (fun t => R t*b t*c t) := by
  apply (((Approx.const radius_cont).mul h).mul j).congr
  intro s t _
  dsimp only [partialSeries,expansion,term,grad,diff]
  rw [Finset.mul_sum (a := R t),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gradient (hm : 4 ≤ m) (h : Estimate (m+1) f A) (j : Estimate (m+1) g B)
    (hb : ContinuousOn b heights) (hc : ContinuousOn c heights)
    (hd : ∀ t ∈ strip, HasDerivAt f (b t) t) (he : ∀ t ∈ strip, HasDerivAt g (c t) t) :
    Estimate m (fun t => R t * b t * c t) (productBound m 7 * (A*B)) := by
  obtain ⟨x,hx,ha⟩ := h.coeff
  obtain ⟨y,hy,hb'⟩ := j.coeff
  have hi : Reflects 1 f := fun t ht => by rw [one_mul,h.invariant t ht]
  have hj : Reflects 1 g := fun t ht => by rw [one_mul,j.invariant t ht]
  have hs : Invariant (fun t => R t * b t * c t) := by
    intro t ht
    simp only [R,neg_sq,hi.derivative hb hd t ht,hj.derivative hc he t ht]
    ring
  have hf := derivative_approx hm h.cont h.invariant hx hb hd
  have hg := derivative_approx hm j.cont j.invariant hy hc he
  exact (grad_multiplier.estimate order_grad hm (approx_gradient hf hg) hs).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul ha hb' (norm_nonneg _) h.nonneg)
      (productBound_nonneg _ (by norm_num)))

theorem Flux.gradient (h : Flux u p w) (hm : 4 ≤ m) (hu : Stable (m+1) u) :
    Stable m (fun a t => R t * p a t * p a t) := by
  obtain ⟨⟨A,ha,h₁⟩,B,hb,h₂⟩ := hu
  have hp := productBound_nonneg m (by norm_num : (0:ℝ) ≤ 7)
  refine ⟨⟨productBound m 7 * (A*A),by positivity,?_⟩,2*productBound m 7*A*B,by positivity,?_⟩
  · intro a
    exact Change.gradient hm (h₁ a) (h₁ a) (h a).slope (h a).slope (h a).first (h a).first
  intro a
  have hd := (h a).sub (h (origin k))
  have he := (Change.gradient hm (h₂ a) (h₁ a) hd.slope (h a).slope hd.first (h a).first).add
    (Change.gradient hm (h₁ (origin k)) (h₂ a) (h (origin k)).slope hd.slope
      (h (origin k)).first hd.first)
  apply (he.mono (b := 2*productBound m 7*A*B*a.d) (le_of_eq (by ring))).congr
  intro t _
  dsimp only [diffBase]
  ring

end Vacuum.Fixed.Zonal.Change
