module

public import Vacuum.Geometry.ReferenceTile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A positive-volume example of the full signed estimate for every
order. Both halves have a genuine null interface, a normalized chart,
the stated regularity and all the simultaneous physical norm inputs.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Reference

open Shell Set Filter MeasureTheory

def a : Vec := ![-(1/4),1,-1,-1]
def b : Vec := ![0,2,1,1]
def c : Vec := ![0,1,-1,-1]
def d : Vec := ![1/4,2,1,1]

def boxes := Icc a b ∪ Icc c d

theorem left_tile : Tile a b := by
  constructor
  · intro i; fin_cases i <;> norm_num [a,b]
  · intro x hx
    have ha := hx.1 0
    have hb := hx.2 0
    simp [a,b] at ha hb
    exact ⟨abs_le.mpr ⟨by simpa using ha,by linarith⟩,hx.1 1,hx.2 1⟩

theorem right_tile : Tile c d := by
  constructor
  · intro i; fin_cases i <;> norm_num [c,d]
  · intro x hx
    have ha := hx.1 0
    have hb := hx.2 0
    simp [c,d] at ha hb
    exact ⟨abs_le.mpr ⟨by linarith,by simpa using hb⟩,hx.1 1,hx.2 1⟩

theorem compact : IsCompact boxes := isCompact_Icc.union isCompact_Icc

theorem included : boxes ⊆ patch :=
  (union_subset left_tile.width right_tile.width).trans full_inside

theorem join : Joint spacetime spacetime field field a b c d := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  intro y hy
  let x := (0 : Fin 4).insertNth (α:=fun _ => ℝ) 0 y
  have hx : x ∈ Icc a b := Fin.insertNth_mem_Icc.mpr ⟨right_mem_Icc.mpr (left_tile.ordered 0),hy⟩
  have hh : FrontAt spacetime field x := by
    refine ⟨((left_tile.smooth 0).chart x hx).optical,by simp [x],?_⟩
    apply Eventually.of_forall
    intro z hz i
    fin_cases i <;> simp [field]
  exact ⟨hh,hh,Eventually.of_forall (fun _ _ => ⟨rfl,rfl,fun _ => rfl⟩)⟩

theorem bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ boxes, spacetime.volumeDensity x ≤ D := by
  have hm : boxes ⊆ spacetime.domain := fun _ hx => (included hx).1
  obtain ⟨D,hD⟩ := compact.exists_bound_of_continuousOn (spacetime.volumeContinuous hm)
  exact ⟨|D|,abs_nonneg D,fun x hx =>
    (le_abs_self _).trans ((hD x hx).trans (le_abs_self _))⟩

theorem realized :
    ∃ D : ℝ, 0 ≤ D ∧ IsCompact boxes ∧ boxes ⊆ patch ∧ spacetime.IsVacuum ∧
      0 < spacetime.volumeOn (Icc a b) (Icc a b) ∧
      0 < spacetime.volumeOn (Icc c d) (Icc c d) ∧
      Joint spacetime spacetime field field a b c d ∧
      ∀ n, SmoothBox spacetime field n a b ∧ SmoothBox spacetime field n c d ∧
      ShellNorms n spacetime field (spacetime.volumeOn (Icc a b)) boxes D 0 ∧
      ShellNorms n spacetime field (spacetime.volumeOn (Icc c d)) boxes D 0 := by
  obtain ⟨D,hD,hd⟩ := bound
  exact ⟨D,hD,compact,included,vacuum,left_tile.positive_volume,right_tile.positive_volume,join,
    fun n => ⟨left_tile.smooth n,right_tile.smooth n,
      left_tile.norms n subset_union_left hD hd,right_tile.norms n subset_union_right hD hd⟩⟩

end Vacuum.Geometry.Spin.Spherical.Calc.Reference
