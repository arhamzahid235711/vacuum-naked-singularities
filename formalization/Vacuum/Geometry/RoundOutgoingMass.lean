module

public import Vacuum.Geometry.RoundTileControl

/-!
The paired integrated outgoing Codazzi estimate. Its left side
is the extra angular derivative of the complex trace including
the twist. Qualitative regularity for integration follows from
the isometric atlas.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory Filter Complex
open scoped ComplexConjugate

variable {T : Set BasePlane} {n : ℕ} {M : Lorentz} {E : Tetrad} {K : Set Vec}

theorem outgoing_value (ht : IsCompact T) (h : ∀ p ∈ T, ∀ z,
    Reserve M E (n+1) (place p.1 p.2 z)) :
    SliceMass T (fun p => slice p.1 p.2 (shearAndAngle n (Cbar M E)))
      (∫ x in tile T, shearAndAngle n (Cbar M E) x) := by
  have hr : TileRegular T (n+1) (Cbar M E) := fun p hp z =>
    ((h p hp z).weaken (Nat.le_succ n)).entry_regular .Cbar
  exact slice_mass ht.measurableSet ((hr.angular_finite ht).add
    ((hr.weaken (Nat.le_succ n)).sum_finite ht))

theorem outgoing_derivative (ht : IsCompact T) (h : ∀ p ∈ T, ∀ z,
    Reserve M E (n+1) (place p.1 p.2 z)) :
    SliceMass T (fun p => slice p.1 p.2 (angularSum n (outgoingPair M E)))
      (∫ x in tile T, angularSum n (outgoingPair M E) x) := by
  apply TileRegular.derivative _ ht
  intro p hp z
  have he : outgoingPair M E = fun y => conj (shapeScalar M E 1 y) := by
    funext y
    simp [outgoingPair,scalarL_eq]
  rw [he]
  exact conjCLE.contDiff.contDiffAt.comp _
    (shape_regular ((h p hp z).weaken (Nat.le_succ n)) 1).2

theorem outgoing_integral (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M N E F}, IsCompact T → tile T ⊆ K →
      (∀ p ∈ T, Atlas M N E F n p.1 p.2) →
      (∫ x in tile T, angularSum n (outgoingPair M E) x) ≤
      C * ((∫ x in tile T, shearAndAngle n (Cbar M E) x) +
        (∫ x in tile T, shearAndAngle n (Cbar N F) x) +
       ((∫ x in tile T, sumSq n (rawSource M E 1) x) +
        (∫ x in tile T, sumSq n (rawSource N F 1) x))) := by
  obtain ⟨C,hC,he⟩ := outgoing_gain n hc hk
  refine ⟨C,hC,?_⟩
  intro T M N E F ht hs h
  have hh (p : BasePlane) (hp : p ∈ T) := (h p hp).pair (a:=1) (.inr rfl)
  have ha : TileRegular T n (rawSource M E 1) :=
    fun p hp => (hh p hp).first.regular.weaken (Nat.le_succ n)
  have hb : TileRegular T n (rawSource N F 1) :=
    fun p hp => (hh p hp).second.regular.weaken (Nat.le_succ n)
  have hx := outgoing_derivative ht fun p hp => (h p hp).regular₁
  have hy := outgoing_value ht fun p hp => (h p hp).regular₁
  have hz := outgoing_value ht fun p hp => (h p hp).regular₂
  have hw := ((hy.add hz).add ((ha.value ht).add (hb.value ht))).mul C
  exact hx.le hw ht.measurableSet fun p hp => he _ _ _ _ _ _ (tile_on hs hp) (h p hp)

end Vacuum.Geometry.Spin.Spherical.Round
