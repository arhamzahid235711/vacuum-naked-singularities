module

public import Vacuum.Geometry.RoundTileMass
import Mathlib.Tactic.Positivity

/-!
Finite-order angular and conormal estimates integrated over compact
unions of complete cuts. The slice norms are controlled by the
unweighted Lebesgue volume integrals in the actual coordinate chart.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Set Filter
open scoped Topology

variable {T : Set BasePlane} {f g : Scalar} {F : Vec → ℝ} {n : ℕ} {a b : ℝ}
  {H J : BasePlane → ℝ}

structure SliceMass (T : Set BasePlane) (H : BasePlane → ℝ) (a : ℝ) : Prop where
  finite : IntegrableOn H T
  mass : (∫ p in T, H p) = a

theorem slice_mass (ht : MeasurableSet T) (hi : IntegrableOn F (tile T)) :
    SliceMass T (fun p => slice p.1 p.2 F) (∫ x in tile T, F x) :=
  ⟨(tile_integral ht hi).1,(tile_integral ht hi).2.symm⟩

theorem SliceMass.add (h : SliceMass T H a) (h' : SliceMass T J b) :
    SliceMass T (fun p => H p + J p) (a+b) :=
  ⟨h.finite.add h'.finite,(integral_add h.finite h'.finite).trans (congrArg₂ (·+·) h.mass h'.mass)⟩

theorem SliceMass.mul (h : SliceMass T H a) (c : ℝ) :
    SliceMass T (fun p => c * H p) (c*a) :=
  ⟨h.finite.const_mul _,(integral_const_mul _ _).trans (congrArg (c*·) h.mass)⟩

theorem SliceMass.le (h : SliceMass T H a) (h' : SliceMass T J b) (ht : MeasurableSet T)
    (hle : ∀ p ∈ T, H p ≤ J p) : a ≤ b :=
  h.mass.symm.trans_le ((setIntegral_mono_on h.finite h'.finite ht hle).trans_eq h'.mass)

def TileRegular (T : Set BasePlane) (n : ℕ) (f : Scalar) :=
  ∀ p ∈ T, sliceReg n f p.1 p.2

namespace TileRegular

theorem regular (h : TileRegular T n f) {x : Vec} (hx : x ∈ tile T) :
    ContDiffAt ℝ n f x := by
  have he : place (x 0) (x 1) (angles x) = x := by funext i; fin_cases i <;> rfl
  exact he ▸ h _ (tile_iff.mp hx).1 (angles x)

theorem weaken (h : TileRegular T n f) {k : ℕ} (hk : k ≤ n) : TileRegular T k f :=
  fun _ hp => (h _ hp).weaken hk

theorem sum_finite (h : TileRegular T n f) (ht : IsCompact T) :
    IntegrableOn (sumSq n f) (tile T) :=
  ContinuousOn.integrableOn_compact (tile_compact ht)
    (fun _ hx => (sumSq_cont (h.regular hx)).continuousWithinAt)

theorem angular_finite (h : TileRegular T (n+1) f) (ht : IsCompact T) :
    IntegrableOn (angularSum n f) (tile T) :=
  ContinuousOn.integrableOn_compact (tile_compact ht) (fun _ hx =>
    ((sumSq_cont (du_reg (h.regular hx) 2)).add
      (sumSq_cont (du_reg (h.regular hx) 3))).continuousWithinAt)

theorem value (h : TileRegular T n f) (ht : IsCompact T) :
    SliceMass T (fun p => slice p.1 p.2 (sumSq n f)) (∫ x in tile T, sumSq n f x) :=
  slice_mass ht.measurableSet (h.sum_finite ht)

theorem derivative (h : TileRegular T (n+1) f) (ht : IsCompact T) :
    SliceMass T (fun p => slice p.1 p.2 (angularSum n f)) (∫ x in tile T, angularSum n f x) :=
  slice_mass ht.measurableSet (h.angular_finite ht)

theorem congr (h : TileRegular T n f) (he : ∀ p ∈ T, ∀ z, g =ᶠ[𝓝 (place p.1 p.2 z)] f) :
    TileRegular T n g :=
  fun _ hp z => (h _ hp z).congr_of_eventuallyEq (he _ hp z)

end TileRegular
end Vacuum.Geometry.Spin.Spherical.Round
