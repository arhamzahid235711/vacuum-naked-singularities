module

public import Vacuum.Geometry.TiltPrice

/-!
Uniform estimates for the reciprocal difference, the prescribed
slopes, and the angular gradient of the shift. The sample class
does not prescribe any quantitative bound at high order.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Set Filter
open scoped Topology

structure TiltSample (n : ℕ) (K : Set Vec) where
  x : Vec
  mem : x ∈ K
  f : Vec → ℝ
  z : Slopes
  regular : ContDiffAt ℝ (↑(n+1:ℕ)) f x
  regular_z : ContDiffAt ℝ n (slope z) x
  positive : 0 < shifted f x
  small : tiltSize (low n) f z x ≤ 1
  absorb : absorption n (relative f) x

namespace TiltSample

variable {n k : ℕ} {K : Set Vec}

def size (k : ℕ) (s : TiltSample n K) := tiltSize k s.f s.z s.x

abbrev Fit (F : TiltSample n K → Scalar) := Levels x n F (size n) (size (low n))

theorem lifted (s : TiltSample n K) : ContDiffAt ℝ (↑(n+1:ℕ)) (liftReal s.f) s.x :=
  ofRealCLM.contDiff.contDiffAt.comp _ s.regular

theorem shift (n : ℕ) (K : Set Vec) : Fit (fun s : TiltSample n K => liftReal s.f) := by
  have he (k : ℕ) (hk : k ≤ n) : Rated x k (fun s : TiltSample n K => liftReal s.f) (size k) :=
    (Rated.self fun s => s.lifted.of_le
      (Nat.cast_le.mpr (hk.trans (Nat.le_succ _)))).mono fun _ => tiltSize_input ..
  exact ⟨he n le_rfl,he _ (low_le _)⟩

theorem slope_fit (n : ℕ) (K : Set Vec) : Fit (fun s : TiltSample n K => slope s.z) := by
  have he (k : ℕ) (hk : k ≤ n) : Rated x k (fun s : TiltSample n K => slope s.z) (size k) := by
    apply (Rated.self fun s => s.regular_z.of_le (Nat.cast_le.mpr hk)).mono
    exact fun _ => le_add_of_nonneg_left (add_nonneg (sumSq_nonneg ..) (angularSum_nonneg ..))
  exact ⟨he n le_rfl,he _ (low_le _)⟩

theorem tilt_direction (n : ℕ) (K : Set Vec) {i : Slot} (hi : Horizontal i) :
    Fit (fun s : TiltSample n K => du i (liftReal s.f)) := by
  have he (k : ℕ) (hk : k ≤ n) :
      Rated x k (fun s : TiltSample n K => du i (liftReal s.f)) (size k) := by
    apply (Rated.self fun s => (du_reg s.lifted i).of_le (Nat.cast_le.mpr hk)).mono
    intro s
    exact ((angularSum_ge hi _ _ _).trans
      (le_add_of_nonneg_left (sumSq_nonneg ..))).trans (le_add_of_nonneg_right (sumSq_nonneg ..))
  exact ⟨he n le_rfl,he _ (low_le _)⟩

theorem gradient_fit (n : ℕ) (K : Set Vec) : Fit (fun s : TiltSample n K => slopeGrad s.f) :=
  (tilt_direction n K (.inl rfl)).add ((tilt_direction n K (.inr rfl)).scale I)

theorem gap (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Fit (fun s : TiltSample n K => tiltGap s.f) := by
  have hr : Fit (fun s : TiltSample n K => relative s.f) :=
    (shift n K).smooth rho_coeff hc hk mem
  have hs : Fit (fun (s : TiltSample n K) y => -(rho y * relative s.f y)) := by
    exact ((hr.smooth rho_coeff hc hk mem).scale (-1)).eq fun _ _ => neg_one_mul _
  apply hs.feedback hr _ _ absorb small
  · exact fun s => gap_regular (s.regular.of_le (Nat.cast_le.mpr (Nat.le_succ _)))
      (hk s.mem) s.positive
  · exact fun s => gap_equation (s.regular.differentiableAt (by simp)) (hk s.mem) s.positive

theorem trace_times {F : TiltSample n K → Scalar} (h : Fit F)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Fit (fun s y => tiltTrace s.f y * F s y) := by
  have h₁ := (gap n hc hk).combine h small
  have h₂ := h.smooth rho_coeff hc hk mem
  exact (h₁.sub h₂).eq fun _ _ => by simp [tiltGap,add_mul]

end TiltSample
end Vacuum.Geometry.Spin.Spherical.Round
