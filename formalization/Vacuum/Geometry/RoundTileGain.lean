module

public import Vacuum.Geometry.RoundTileControl
import Mathlib.Tactic.NormNum

/-!
The full incoming mixed gain, including the shear itself. Its first
term supplies the source of (10), its second term is the unweighted
starting average needed for the singular primitive. Both upper
bounds are in terms of the tilted trace and the actual Codazzi error.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set MeasureTheory Filter Transfer
open scoped Topology

variable {T : Set BasePlane} {M N : Lorentz} {E F : Tetrad} {f g : Vec → ℝ}
  {n : ℕ} {K : Set Vec}

theorem tilted_full (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N E F f g u v, onTile K u v →
      Atlas M N E F n u v → Offsets f g n u v →
      slice u v (angularSum n (Bm M E)) + slice u v (sumSq n (Bm M E)) ≤ C *
        (slice u v (angularSum n (deltaTrace M E f)) +
          slice u v (angularSum n (deltaTrace N F g)) +
          slice u v (sumSq n (deltaSource M E f)) +
          slice u v (sumSq n (deltaSource N F g))) := by
  obtain ⟨C,hC,hb⟩ := RotationBound.shear (rotation_comparison true n hc hk) hc hk
  refine ⟨C,hC,fun M N E F f g u v ht h hl => ?_⟩
  have h' (A B : System) (hp : Pair A B n u v) :=
    hb _ _ _ _ ht (hp.first.target_reg true) ⟨A,B,hp,rfl,rfl⟩
  simpa only [target,bill,spin,physical,System.difference,isotropic,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false,sub_zero,sub_neg_eq_add,delta_slice h.optical₁,
    delta_slice h.optical₂,shearN_eq,deltaSource] using
    h' _ _ ((h.pair (a:=0) (.inl rfl)).difference hl.pair)

structure IncomingAtlas (T : Set BasePlane) (n : ℕ) (M N : Lorentz) (E F : Tetrad)
    (f g : Vec → ℝ) : Prop where
  compact : IsCompact T
  atlas : ∀ p ∈ T, Atlas M N E F n p.1 p.2
  offsets : ∀ p ∈ T, Offsets f g n p.1 p.2

namespace IncomingAtlas

variable (h : IncomingAtlas T n M N E F f g)
include h

theorem shape : TileRegular T (n+1) (Bm M E) :=
  fun p hp => ((h.atlas p hp).pair (a:=0) (.inl rfl)).first.shape.weaken (by omega)

theorem trace₁ : TileRegular T (n+1) (deltaTrace M E f) := by
  intro p hp z
  have ha := h.atlas p hp
  have hs := ((ha.pair (a:=0) (.inl rfl)).difference (h.offsets p hp).pair).first
  apply (hs.trace.weaken (k:=n+1) (by omega) z).congr_of_eventuallyEq
  exact (ha.optical₁ z).optical_near.mono fun _ hy => congrArg (· - _) hy.scalarN_eq.symm

theorem trace₂ : TileRegular T (n+1) (deltaTrace N F g) := by
  intro p hp z
  have ha := h.atlas p hp
  have hs := ((ha.pair (a:=0) (.inl rfl)).difference (h.offsets p hp).pair).second
  apply (hs.trace.weaken (k:=n+1) (by omega) z).congr_of_eventuallyEq
  exact (ha.optical₂ z).optical_near.mono fun _ hy => congrArg (· - _) hy.scalarN_eq.symm

theorem source₁ : TileRegular T n (deltaSource M E f) := by
  intro p hp
  have hv := (((h.atlas p hp).pair (a:=0) (.inl rfl)).difference (h.offsets p hp).pair).first
  simpa only [System.difference,physical,isotropic,sub_neg_eq_add,deltaSource] using
    hv.regular.weaken (Nat.le_succ _)

theorem source₂ : TileRegular T n (deltaSource N F g) := by
  intro p hp
  have hv := (((h.atlas p hp).pair (a:=0) (.inl rfl)).difference (h.offsets p hp).pair).second
  simpa only [System.difference,physical,isotropic,sub_neg_eq_add,deltaSource] using
    hv.regular.weaken (Nat.le_succ _)

end IncomingAtlas

theorem tilted_integral (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M N E F f g}, tile T ⊆ K → IncomingAtlas T n M N E F f g →
      (∫ x in tile T, angularSum n (Bm M E) x) + (∫ x in tile T, sumSq n (Bm M E) x) ≤
      C * ((∫ x in tile T, angularSum n (deltaTrace M E f) x) +
        (∫ x in tile T, angularSum n (deltaTrace N F g) x) +
        (∫ x in tile T, sumSq n (deltaSource M E f) x) +
        (∫ x in tile T, sumSq n (deltaSource N F g) x)) := by
  obtain ⟨C,hC,he⟩ := tilted_full n hc hk
  refine ⟨C,hC,?_⟩
  intro T M N E F f g hs h
  have ht := h.compact
  have hx := (h.shape.derivative ht).add ((h.shape.weaken (Nat.le_succ _)).value ht)
  have ha := (h.trace₁.derivative ht).add (h.trace₂.derivative ht)
  have hb := ((ha.add (h.source₁.value ht)).add (h.source₂.value ht)).mul C
  exact hx.le hb ht.measurableSet fun p hp =>
    he _ _ _ _ _ _ _ _ (tile_on hs hp) (h.atlas _ hp) (h.offsets _ hp)

end Vacuum.Geometry.Spin.Spherical.Round
