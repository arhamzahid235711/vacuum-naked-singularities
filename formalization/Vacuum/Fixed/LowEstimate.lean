module

public import Vacuum.Fixed.MomentBands
public import Vacuum.Fixed.TrialLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite projection bound for the first curl

The proof uses only a uniform error of the scalar functions in
marked coordinates. The multiplier is the largest weight on the
projected band times the square root of the area of the sphere.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal
open Meridian

def bandWeight (k n : ℕ) := freq n^(k+2) * √(4*π)

theorem bandWeight_pos (k n : ℕ) : 0 < bandWeight k n :=
  mul_pos (pow_pos (freq_pos n) _) (by positivity)

theorem freq_mono : Monotone freq := by
  intro i j hij
  unfold freq eigen
  gcongr

variable {k n : ℕ} {f g : ℝ → ℝ} {x y : Coeff} {a : ℝ}

theorem low_estimate (n : ℕ) (hf : ContinuousOn f heights) (hg : ContinuousOn g heights)
    (hx : Represents k x f) (hy : Represents k y g)
    (he : ∀ t ∈ heights, |f t - g t| ≤ a) :
    ‖project n (x-y)‖ ≤ bandWeight k n * a := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (he 1 (by norm_num [heights]))
  have hm (i) : |moment f i - moment g i| ≤ √(4*π) * a := by
    have h₀ : ContinuousOn (fun t => f t - g t) heights := hf.sub hg
    have hp := (moment_bound h₀ i).trans (pair_small h₀ he)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),← moment_sub hf hg]
    exact hp
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (bandWeight_pos k n).le ha)).mpr
  intro i
  have hw := pow_le_pow_left₀ (freq_pos (i.val+1)).le (freq_mono (Nat.succ_le_of_lt i.isLt)) (k+2)
  change ‖freq (i.val+1)^2 * (x (i.val+1) - y (i.val+1))‖ ≤ _
  rw [hx.coordinate,hy.coordinate,← mul_sub,← mul_assoc,← pow_add,add_comm 2,
    Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos (freq_pos _) _),bandWeight,mul_assoc]
  exact mul_le_mul hw (hm _) (abs_nonneg _) (pow_pos (freq_pos n) _).le

private theorem segment_le {p : ℝ → ℝ} (hf : ContinuousOn f heights)
    (hd : ∀ t ∈ strip, HasDerivAt f (p t) t)
    (hb : ∀ t ∈ strip, |p t| ≤ a)
    {s t : ℝ} (hs : s ∈ heights) (ht : t ∈ heights) (h : s ≤ t) :
    |f t - f s| ≤ a * |t-s| := by
  rcases eq_or_lt_of_le h with he|hlt
  · simp [he]
  have ho : Ioo s t ⊆ strip := fun _ hx => ⟨hs.1.trans_lt hx.1,hx.2.trans_le ht.2⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f p hlt
    (hf.mono (Icc_subset_Icc hs.1 ht.2)) (fun x hx => hd x (ho hx))
  rw [← (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb c (ho hc)) (abs_nonneg _)

theorem segment_bound {p : ℝ → ℝ} (hf : ContinuousOn f heights)
    (hd : ∀ t ∈ strip, HasDerivAt f (p t) t)
    (hb : ∀ t ∈ strip, |p t| ≤ a)
    {s t : ℝ} (hs : s ∈ heights) (ht : t ∈ heights) :
    |f t - f s| ≤ a * |t-s| := by
  rcases le_total s t with h|h
  · exact segment_le hf hd hb hs ht h
  rw [abs_sub_comm,abs_sub_comm t]
  exact segment_le hf hd hb ht hs h

/-- The dual flux is controlled by the first curl alone, using
whichever pole is closer. -/
theorem Twist.Regular.flux_le {z : Twist} (hz : z.Regular) (ha : 0 ≤ a)
    (h : ∀ t ∈ strip, |z.A t| ≤ a) (t : ℝ) (ht : t ∈ heights) :
    |R t*z.b t| ≤ a := by
  have hf : ContinuousOn (fun t => R t*z.b t) heights := radius_cont.mul hz.val
  rcases le_total 0 t with ht'|ht'
  · have hb := segment_bound hf hz.curl h (show (1:ℝ) ∈ heights by norm_num [heights]) ht
    have hl : |t-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith [ht.2]⟩
    simpa [R] using hb.trans (mul_le_of_le_one_right ha hl)
  have hb := segment_bound hf hz.curl h (show (-1:ℝ) ∈ heights by norm_num [heights]) ht
  have hl : |t-(-1)| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith⟩
  simpa [R] using hb.trans (mul_le_of_le_one_right ha hl)

end Vacuum.Fixed.Zonal
