module

public import Vacuum.Geometry.WordTrace
import Mathlib.Tactic.LinearCombination

/-!
All commutations, both signs of u and all the oriented boundary terms.
The two metrics may be regularized by different smooth extensions.
The only interfacial condition is a common first jet of the metric
and common frame values along the characteristic face.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set MeasureTheory Shell

structure Joint (M N : Lorentz) (E F : Tetrad) (a b c d : Vec) : Prop where
  left : b 0 = 0
  right : c 0 = 0
  lower : a ∘ (0 : Fin 4).succAbove = c ∘ (0 : Fin 4).succAbove
  upper : b ∘ (0 : Fin 4).succAbove = d ∘ (0 : Fin 4).succAbove
  trace : ∀ y : Fin 3 → ℝ, y ∈ Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove) →
    JetMatch M N E F ((0 : Fin 4).insertNth (α := fun _ => ℝ) 0 y)

variable {M N : Lorentz} {E F : Tetrad} {a b c d : Vec}
    {K : Set Vec} {n : ℕ} {D : ℝ}

theorem Joint.normal (h : Joint M N E F a b c d) (hm : M.IsVacuum) (hn : N.IsVacuum)
    (hl : SmoothBox M E n a b) (hr : SmoothBox N F n c d) (C : Cutoff) :
    Lorentz.FrontMatch M N (hierarchy n C M E) (hierarchy n C N F) a b c d := by
  refine ⟨h.left,h.right,h.lower,h.upper,?_⟩
  intro y hy
  have hz : (0:ℝ) ∈ Icc (a 0) (b 0) := h.left ▸ right_mem_Icc.mpr (hl.ordered 0)
  have ht : (0:ℝ) ∈ Icc (c 0) (d 0) := h.right ▸ left_mem_Icc.mpr (hr.ordered 0)
  have hy' := hy
  rw [h.lower,h.upper] at hy'
  exact hierarchy_normal (h.trace y hy) hm hn (hl.reserve (Fin.insertNth_mem_Icc.mpr ⟨hz,hy⟩))
    (hr.reserve (Fin.insertNth_mem_Icc.mpr ⟨ht,hy'⟩)) C

theorem signed_hierarchy (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M N : Lorentz} {E F : Tetrad} {a b c d : Vec} {ε η : ℝ},
      M.IsVacuum → N.IsVacuum → SmoothBox M E n a b → SmoothBox N F n c d →
      Joint M N E F a b c d →
      ShellNorms n M E (M.volumeOn (Icc a b)) K D ε →
      ShellNorms n N F (N.volumeOn (Icc c d)) K D η → ∀ C : Cutoff,
      N.faceFlux (hierarchy n C N F) c d 0 (d 0) -
        M.faceFlux (hierarchy n C M E) a b 0 (a 0) +
        M.sideFlux (hierarchy n C M E) a b + N.sideFlux (hierarchy n C N F) c d +
        C.μ/256 * (bulkIntegral n M E a b + bulkIntegral n N F c d) ≤
      A * (ε^4 + η^4) := by
  obtain ⟨A,hA,he⟩ := box_estimate n hc hk hD
  refine ⟨A,hA,?_⟩
  intro M N E F a b c d ε η hm hn hl hr h hp hq C
  rw [← (h.normal hm hn hl hr C).outer]
  linear_combination he hl (Or.inl h.left.le) hp C + he hr (Or.inr h.right.ge) hq C

end Vacuum.Geometry.Spin.Spherical.Calc
