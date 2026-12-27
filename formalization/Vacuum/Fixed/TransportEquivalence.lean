module

public import Vacuum.Fixed.InverseComposition
import Mathlib.Tactic.Linarith

/-!
# The scalar equivalence from the inverse squared height

All pullback estimates use a single measured axis. The opposite
map is required to have its ordinary chart regularity and to be
a genuine inverse on the meridian.
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal.Change

variable {k : ℕ} {a : Axis k} {r : Relabel}

theorem Axis.reverse_acts (a : Axis k) (hk : 15 ≤ k) (ht : Tiny (k-2) a.d)
    (hr : r.Regular) (ho : r.Equivariant) (h₁ : r.F 1 = 1) (hl : LeftInvOn a.F r.F heights) :
    Acts k r.F := by
  have ha := hl (right_mem_Icc.mpr ordered)
  rw [h₁] at ha
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  obtain ⟨d,e,c,h⟩ := a.factors (by omega) ht ha
  obtain ⟨p,w,hf,_,_⟩ := (coordinate_jets (k := m+2) (n := 0+2) (by omega)).flux
  obtain ⟨B,_,hb⟩ := (hf.down (stable_coordinate (m+2))).bound
  have hv : Reverse m a r d e c p w :=
    ⟨hr,ho,h₁,hl,h,ha,h.lower_slope ha,hf,⟨B,hb a⟩,h.principal_mem (by omega),
      h.principal_bound,h.principal_eq hf⟩
  exact hv.acts (by omega) (by omega) le_rfl

theorem Axis.equivalence (a : Axis k) (hk : 15 ≤ k) (ht : Tiny (k-2) a.d)
    (hr : r.Regular) (ho : r.Equivariant) (h₁ : r.F 1 = 1) (hl : LeftInvOn a.F r.F heights) :
    ∃ e, InverseAt k a r e ∧ ∀ v, Represents k (e v) (series k 0 v ∘ a.F) := by
  have ha := hl (right_mem_Icc.mpr ordered)
  rw [h₁] at ha
  obtain ⟨e,he,hu⟩ := (a.acts hk ht ha).transport (a.reverse_acts hk ht hr ho h₁ hl)
    (by omega) hl (right_inverse hr ho h₁ hl)
  exact ⟨e,⟨hr,hl,he⟩,hu⟩

theorem transport_radius (hk : 15 ≤ k) : ∃ R, 0 < R ∧
    ∀ (a : Axis k) (r : Relabel), a.d ≤ R → r.Regular → r.Equivariant → r.F 1 = 1 →
      LeftInvOn a.F r.F heights → ∃ e, InverseAt k a r e ∧
        ∀ v, Represents k (e v) (series k 0 v ∘ a.F) := by
  obtain ⟨R,hR,hu⟩ := tiny_radius (k-2)
  exact ⟨R,hR,fun a _ hd => a.equivalence hk (hu _ hd)⟩

end Vacuum.Fixed.Zonal.Change
