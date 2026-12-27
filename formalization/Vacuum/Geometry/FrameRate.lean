module

public import Vacuum.Geometry.FrameControl

/-!
Restart the pointwise force estimates with only the already
transported trace, boost and shear in the linear terms.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter Set
open scoped Topology ComplexConjugate

def beforeFrame (n : ℕ) : Earlier := fun M E f z x =>
  propagatedSize n M E f z x + sumSq n (Bm M E) x

def beforeShift (n : ℕ) : Earlier := fun M E f z x =>
  beforeFrame n M E f z x + sumSq n (deltaLong M E f z) x

namespace SourcePoint

variable {K : Set Vec} {n : ℕ} {g : SourcePoint n K → Scalar}

def prior (s : SourcePoint n K) := beforeFrame n s.M s.E s.f s.z s.x
def added (s : SourcePoint n K) := beforeShift n s.M s.E s.f s.z s.x
def base (s : SourcePoint n K) := s.charge + s.prior
def last (s : SourcePoint n K) := s.charge + s.added

abbrev FrameRate (g : SourcePoint n K → Scalar) :=
  Rated loc n g (fun s => mag (-(5/6)) s.x * s.base)

abbrev ShiftRate (g : SourcePoint n K → Scalar) :=
  Rated loc n g (fun s => mag (-(5/6)) s.x * s.last)

theorem data (s : SourcePoint n K) : TiltFrame n s.f s.z s.x :=
  ⟨s.regular,s.regular_z,s.steady⟩

theorem prior_nonneg (s : SourcePoint n K) : 0 ≤ s.prior :=
  add_nonneg (propagated_nonneg ..) (sumSq_nonneg ..)

theorem base_nonneg (s : SourcePoint n K) : 0 ≤ s.base :=
  add_nonneg s.charge_nonneg s.prior_nonneg

theorem base_last (s : SourcePoint n K) : s.base ≤ s.last :=
  add_le_add le_rfl (le_add_of_nonneg_right (sumSq_nonneg ..))

theorem here (h : Charge g) : FrameRate g :=
  h.mono fun s => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right s.prior_nonneg) (mag_nonneg ..)

theorem next (h : FrameRate g) : ShiftRate g :=
  h.mono fun s => mul_le_mul_of_nonneg_left s.base_last (mag_nonneg ..)

theorem frame_linear (hr : ∀ s, ContDiffAt ℝ n (g s) s.x)
    (he : ∀ s, sumSq n (g s) s.x ≤ s.prior) : FrameRate g :=
  (Rated.self hr).mono fun s => ((he s).trans
    (le_add_of_nonneg_left s.charge_nonneg)).trans
      (le_mul_of_one_le_left s.base_nonneg s.singular_ge)

theorem frame_trace (n : ℕ) (K : Set Vec) :
    FrameRate (fun s : SourcePoint n K => deltaTrace s.M s.E s.f) :=
  frame_linear (fun s =>
    (s.data.delta_scalar s.classical.optical s.classical.reserve).of_le
      (Nat.cast_le.mpr (Nat.le_succ _)))
    (fun _ => propagated_trace.trans (le_add_of_nonneg_right (sumSq_nonneg ..)))

theorem frame_shear (n : ℕ) (K : Set Vec) :
    FrameRate (fun s : SourcePoint n K => Bm s.M s.E) :=
  frame_linear (fun s =>
    (s.classical.reserve.entry_regular .Bm).of_le (Nat.cast_le.mpr (Nat.le_succ _)))
    (fun _ => le_add_of_nonneg_left (propagated_nonneg ..))

theorem frame_boost (n : ℕ) (K : Set Vec) :
    FrameRate (fun s : SourcePoint n K => deltaBoost s.M s.E s.f s.z) :=
  frame_linear (fun s => s.data.delta_boost s.classical.optical s.classical.reserve)
    (fun _ => propagated_boost.trans (le_add_of_nonneg_right (sumSq_nonneg ..)))

theorem shift_long (n : ℕ) (K : Set Vec) :
    ShiftRate (fun s : SourcePoint n K => deltaLong s.M s.E s.f s.z) :=
  (Rated.self fun s => s.data.delta_long s.classical.reserve).mono fun s =>
    ((le_add_of_nonneg_left s.prior_nonneg).trans
      (le_add_of_nonneg_left s.charge_nonneg)).trans
        (le_mul_of_one_le_left (s.base_nonneg.trans s.base_last) s.singular_ge)

end SourcePoint
end Vacuum.Geometry.Spin.Spherical.Round
