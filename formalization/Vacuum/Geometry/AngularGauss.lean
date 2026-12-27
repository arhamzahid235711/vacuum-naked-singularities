module

public import Vacuum.Geometry.RoundMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
Gauss on the wedge with all angular faces removed, retaining the
two true moving faces and both v faces. Neither chart needs a limit
at an artificial pole. The fields come from a coordinate pushforward
on the compact mutual collar.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Set MeasureTheory

def timeNet (r : Wedge) (M : Lorentz) (X : Vec → Vec) (a b : Vec) :=
  r.change M (localize X) a b 0 + r.change M (localize X) a b 1

variable {M N : Lorentz} {X Y : Vec → Vec} {a b : Vec} {r : Wedge}

theorem zero_angular (r : Wedge) (M : Lorentz) (X : Vec → Vec) (a b : Vec)
    (i : Fin 4) (t : ℝ) (hi : i=2 ∨ i=3) (ht : t^2 = 4) :
    r.face M (localize X) a b i t = 0 := by
  have he (y : Fin 3 → ℝ) :
      r.piola (M.densitize (localize X)) (i.insertNth (α:=fun _ => ℝ) t y) i = 0 := by
    let x := i.insertNth (α:=fun _ => ℝ) t y
    have hv : x i = t := by simp [x]
    have hh : 4 ≤ angularSize (r.map x) := by
      change 4 ≤ angularSize x
      rw [size_eq]
      rcases hi with rfl|rfl
      · rw [hv,ht]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [hv,ht]
        exact le_add_of_nonneg_left (sq_nonneg _)
    have ho : M.densitize (localize X) (r.map x) = 0 := by
      simp only [Lorentz.densitize,localize,partition_outer hh,zero_smul,smul_zero]
    change r.piola _ x i = 0
    rcases hi with rfl|rfl <;> simp [Wedge.piola,ho]
  unfold Wedge.face
  simp only [he,integral_zero]

theorem time_net (hab : AngularBox a b) (r : Wedge) (M : Lorentz) (X : Vec → Vec) :
    r.net M (localize X) a b = timeNet r M X a b := by
  have h₂ : r.change M (localize X) a b 2 = 0 := by
    rw [Wedge.change,zero_angular _ _ _ _ _ _ _ (.inl rfl) (by rw [hab.right]; norm_num),
      zero_angular _ _ _ _ _ _ _ (.inl rfl) (by rw [hab.left]; norm_num),sub_zero]
  have h₃ : r.change M (localize X) a b 3 = 0 := by
    rw [Wedge.change,zero_angular _ _ _ _ _ _ _ (.inr rfl) (by rw [hab.top]; norm_num),
      zero_angular _ _ _ _ _ _ _ (.inr rfl) (by rw [hab.bottom]; norm_num),sub_zero]
  rw [Wedge.split,Wedge.sides,h₂,h₃,add_zero,add_zero,timeNet]

theorem round_gauss (hab : AngularBox a b)
    (hl : r.Regular M X a b) (hr : r.Regular N Y a b)
    (hg : ∀ x ∈ r.strip a b ∩ collar, M.IsometryAt N changeChart x)
    (ht : ∀ x ∈ r.strip a b ∩ collar, Y (changeChart x) = D (X x) changeChart x) :
    (∫ x, M.divergence X x ∂portion (M.volumeOn (r.strip a b))) +
      (∫ x, N.divergence Y x ∂portion (N.volumeOn (r.strip a b))) =
      timeNet r M X a b + timeNet r N Y a b := by
  rw [← time_net hab,← time_net hab,← partition_gauss hl,← partition_gauss hr]
  linarith only [leakage_cancel hab hl.domain hr.domain hg ht]

end Vacuum.Geometry.Spin.Spherical.Round
