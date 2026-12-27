module

public import Vacuum.Exterior.Inversion

/-!
Avoidance of the excluded pole along every finite characteristic
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior

namespace Rotation
open Axial Forward Geometry
open InnerProductSpace

open Vacuum.Flow

variable {b : Label → Label} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Label → End E} (S : Travel b L) {x : Label} {t : ℝ}

theorem avoid_zero {K} (hb : LipschitzWith K b) (h₀ : b 0 = 0)
    (hx : x ≠ 0) (ht : 0 ≤ t) : S.x t x ≠ 0 := by
  intro h
  let f := fun (_ : ℝ) y => -b y
  let u := fun r => S.x (t-r) x
  have hu : Solves f 0 t u := by
    intro r hr
    have hp : MapsTo (fun r => t-r) (Icc 0 t) (Ici 0) :=
      fun _ h => sub_nonneg.mpr h.2
    have hd := ((hasDerivAt_id' r).const_sub t).hasDerivWithinAt (s := Icc 0 t)
    have he := (S.path x (t-r) (sub_nonneg.mpr hr.2)).scomp r hd hp
    simpa only [neg_smul,one_smul] using! he
  have hv : Solves f 0 t (fun _ => 0) := by
    intro r _
    simp only [f,h₀,neg_zero]
    exact hasDerivWithinAt_const _ _ _
  have he := hu.unique hv (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun _ _ => hb.neg.lipschitzOnWith) (by simpa [u]) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  exact hx (by simpa [u,S.start] using he)

theorem avoid_pole {J : ℝ → Jet} {δ s z : ℝ} (hs : s^2 = 1) (hp : Profile J δ z)
    (hb : b = drift s J) (hx : x ≠ 0) (ht : 0 ≤ t) : S.x t x ≠ 0 := by
  obtain ⟨_,hl⟩ := drift_lipschitz hs hp
  subst b
  exact avoid_zero S hl (by ext i;fin_cases i <;> simp [drift]) hx ht

end Rotation
end Vacuum.Exterior
