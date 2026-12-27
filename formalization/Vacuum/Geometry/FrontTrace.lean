module

public import Vacuum.Geometry.OpticalFront
public import Vacuum.Geometry.SpinCorrected
import Mathlib.Tactic.FinCases

/-!
Trace theorem for two smooth one-sided null geometries. Matching the
first jet of g on the front and the values of the frames implies
matching of the correction and all four less singular curvature slots.
No derivative of the frame normal to the front needs to match.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Filter
open scoped Topology

structure JetMatch (M N : Lorentz) (E F : Tetrad) (x : Vec) : Prop where
  left : FrontAt M E x
  right : FrontAt N F x
  trace : ∀ᶠ y in 𝓝 x, y 0 = 0 →
    M.g y = N.g y ∧ fderiv ℝ M.g y = fderiv ℝ N.g y ∧ ∀ i, E i y = F i y

variable {M N : Lorentz} {E F : Tetrad} {x : Vec}

namespace JetMatch

variable (h : JetMatch M N E F x)
include h

theorem metric : M.g x = N.g x := (h.trace.self_of_nhds h.left.front).1

theorem frame (i : Slot) : E i x = F i x :=
  (h.trace.self_of_nhds h.left.front).2.2 i

theorem symbols : ∀ᶠ y in 𝓝 x, y 0 = 0 → M.Γ y = N.Γ y := by
  filter_upwards [h.trace,M.isOpen.eventually_mem h.left.here.inside,
    N.isOpen.eventually_mem h.right.here.inside] with y hy hm hn
  intro hy₀
  obtain ⟨he,hf,_⟩ := hy hy₀
  ext a b i
  have hh : M.Γ y a b = N.Γ y a b := by
    apply M.g_ext hm
    intro c
    rw [M.koszul hm,he,N.koszul hn]
    simp only [D,hf]
  rw [hh]

theorem symbol : M.Γ x = N.Γ x := h.symbols.self_of_nhds h.left.front

theorem rotation {i : Slot} (hi : i ≠ 0) (j k : Slot) :
    rot M E i j k x = rot N F i j k x := by
  have hd := D_front_congr h.left.front (h.left.tangent hi) (h.left.diff j) (h.right.diff j)
    (h.trace.mono fun _ hy hy₀ => (hy hy₀).2.2 j)
  rw [h.frame i] at hd
  simp only [rot,connection,Lorentz.cov,D_id,id_eq,h.metric,h.symbol,hd,h.frame]

theorem correction_eq :
    correction M E x = correction N F x := by
  simp only [correction,Cbar,Bm,h.rotation (show (2:Slot) ≠ 0 by decide),
    h.rotation (show (3:Slot) ≠ 0 by decide)]

theorem d_symbol {a : Vec} (ha : a 0 = 0) : D a M.Γ x = D a N.Γ x :=
  D_front_congr h.left.front ha (M.Γ_diff h.left.here.inside) (N.Γ_diff h.right.here.inside)
    h.symbols

theorem tangent_curvature {i j : Slot} (hi : i ≠ 0) (hj : j ≠ 0) (k l : Slot) :
    components M E x i j k l = components N F x i j k l := by
  simp only [components,Lorentz.rm,Lorentz.R,h.metric,h.symbol,
    h.d_symbol (h.right.tangent hi),h.d_symbol (h.right.tangent hj),h.frame]

theorem blades (hm : M.IsVacuum) (hn : N.IsVacuum) (i j : Blade)
    (hi : fstSlot i ≠ 0) (hj : sndSlot i ≠ 0) :
    table (W M E x) i j = table (W N F x) i j := by
  unfold W
  rw [← (h.left.here.weyl hm).blade_table,← (h.right.here.weyl hn).blade_table]
  exact h.tangent_curvature hi hj _ _

theorem W_eq (hm : M.IsVacuum) (hn : N.IsVacuum) {i : Fin 5} (hi : i ≠ 0) :
    W M E x i = W N F x i := by
  have h₃ (j : Blade) := h.blades hm hn 3 j (by decide) (by decide)
  have h₅ (j : Blade) := h.blades hm hn 5 j (by decide) (by decide)
  fin_cases i
  · exact (hi rfl).elim
  · apply Complex.ext
    · simpa [table] using h₅ 2
    · simpa [table] using h₅ 1
  · apply Complex.ext
    · simpa [table] using h₃ 1
    · simpa [table] using h₃ 2
  · apply Complex.ext
    · simpa [table] using h₅ 4
    · simpa [table] using h₅ 3
  · apply Complex.ext
    · simpa [table] using h₃ 3
    · simpa [table] using h₃ 4

end JetMatch
end Vacuum.Geometry.Spin
