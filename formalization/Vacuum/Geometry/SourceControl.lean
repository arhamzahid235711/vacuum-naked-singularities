module

public import Vacuum.Geometry.ExceptionalProducts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Each of the eight explicit corrected row sources after removal of
the exceptional term. Squared powers are checked independently before
the products are summed. In particular, only C_L couples an unweighted
row to W₀. Singular B terms there always involve W₂ or higher.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

def rowExponent (i : Slot) : ℝ := if i=0 then -(4/3) else 0

theorem source_atom (n : ℕ) (i : Entry) (j : Fin 5) {c : ℝ}
    (h : c ≤ -(i.exponent+i.exponent) + curvatureExponent j) :
    Demand (fun (s : Site n) x => s.connection i x * s.curvature j x) c :=
  (entry_geometry n i rfl).source (slot_curvature n j rfl) h

theorem source_L (n : ℕ) (i : Slot) :
    Demand (fun (s : Site n) x => (source s.M s.E x).1 i) (rowExponent i) := by
  fin_cases i
  · have h0 := (source_atom n .AL 0 (c:=-(4/3))
        (by norm_num [Entry.exponent,curvatureExponent])).factor 4
    have h1 := (source_atom n .Cm 0 (c:=-(4/3))
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-1)
    have h2 := (source_atom n .BL 1 (c:=-(4/3))
        (by norm_num [Entry.exponent,curvatureExponent])).factor 4
    have h3 := (source_atom n .Am 1 (c:=-(4/3))
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-2)
    have h4 := (source_atom n .Bm 2 (c:=-(4/3))
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-3)
    apply ((((h0.add h1).add h2).add h3).add h4).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,source,Deviations.L]
    ring
  · have h0 := (source_atom n .CL 0 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 1
    have h1 := (source_atom n .AL 1 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 2
    have h2 := (source_atom n .Cm 1 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-2)
    have h3 := (source_atom n .BL 2 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 3
    have h4 := (source_atom n .Bm 3 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-2)
    apply ((((h0.add h1).add h2).add h3).add h4).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,source,Deviations.L]
    ring
  · have h0 := (source_atom n .CL 1 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 2
    have h1 := (source_atom n .Cm 2 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-3)
    have h2 := (source_atom n .BL 3 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 2
    have h3 := (source_atom n .Am 3 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 2
    have h4 := (source_atom n .Bm 4 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-1)
    apply ((((h0.add h1).add h2).add h3).add h4).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,source,Deviations.L]
    ring
  · have h0 := (source_atom n .CL 2 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 3
    have h1 := (source_atom n .AL 3 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-2)
    have h2 := (source_atom n .Cm 3 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-4)
    have h3 := (source_atom n .BL 4 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 1
    have h4 := (source_atom n .Am 4 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 4
    apply ((((h0.add h1).add h2).add h3).add h4).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,source,Deviations.L]
    ring

theorem source_N (n : ℕ) (i : Slot) :
    Demand (fun (s : Site n) x => (source s.M s.E x).2 i) (rowExponent i) := by
  fin_cases i
  · have h0 := (source_atom n .Abar 0 (c:=-(4/3))
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-4)
    have h1 := (source_atom n .Bbar 1 (c:=-(4/3))
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-4)
    apply (h0.add h1).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,source,Deviations.N]
    ring
  · have h0 := (source_atom n .Abar 1 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-2)
    have h1 := (source_atom n .Bbar 2 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-3)
    have h2 := (B_correction n).factor 3
    have h3 := (cubic_demand n).factor 1
    have h4 := (rho_correction n).factor (-3)
    apply ((((h0.add h1).add h2).add h3).add h4).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,source,Deviations.N,rho]
    ring
  · have h0 := (source_atom n .Cbar 1 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-2)
    have h1 := (source_atom n .Bbar 3 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-2)
    apply (h0.add h1).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,source,Deviations.N]
    ring
  · have h0 := (source_atom n .Cbar 2 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-3)
    have h1 := (source_atom n .Abar 3 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor 2
    have h2 := (source_atom n .Bbar 4 (c:=0)
        (by norm_num [Entry.exponent,curvatureExponent])).factor (-1)
    apply ((h0.add h1).add h2).eq
    intro s x
    simp [Site.connection,Site.curvature,connectionField,Entry.extract,source,Deviations.N]
    ring

end Vacuum.Geometry.Spin.Spherical.Calc
