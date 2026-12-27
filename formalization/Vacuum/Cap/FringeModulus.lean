module

public import Vacuum.Cap.SquarePath

/-!
The relative modulus at the closed front from the two propagated high
estimates. Only the reduced order of the trace fields is used. The
working set includes v=1, v=2 and all four angular edges.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Fringe

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

variable {M : ℕ → Lorentz} {E : ℕ → Tetrad} {n k : ℕ} {a b B : ℝ}
    {w : List Slot} {x : Vec}

def Relative (f : ℕ → Vec → ℝ) :=
  ∃ C ≥ 0, ∀ᶠ j in atTop, ∀ x ∈ working, x 0 = 0 → ∀ y ∈ working,
    dist (f j x) (f j y) ≤ C*(dist x y + Real.sqrt (y 0))

theorem modulus (h : AnnularTail M E a b B n k) (hb : 1/5 ≤ b)
    (t : U1) (L : ℂ →L[ℝ] ℝ) (hw : Admits true k w) :
    Relative (fun j => jet w (L ∘ t.value (M j) (E j))) := by
  obtain ⟨A,hA,he⟩ := t.absolute (k+1)
  have hs := includes_work (h.lower.trans (show -(1/2:ℝ) ≤ 0 by norm_num)) hb
  let P := ‖L‖*Real.sqrt A
  let Q := ‖L‖*(2*Real.sqrt (4^k*A))
  have hp : 0 ≤ P := by unfold P; positivity
  have hq : 0 ≤ Q := by unfold Q; positivity
  refine ⟨8*(P+Q),by positivity,?_⟩
  filter_upwards [h.high] with j hj x hx hz y hy
  apply oscillate hx hz hy (add_nonneg hp hq)
  intro z hh
  obtain ⟨hm,hv,hf,hc,hg⟩ := hj
  have hn := h.order
  have hk := hw.1
  obtain ⟨h₁,h₂⟩ := he hm hv hf h.left h.lower h.upper h.right hn hc hg
    h.nonneg h.size _ (hs hh)
  have hd := t.regular ((hm.reserve (hs hh)).weaken (show k ≤ n by omega))
  refine ⟨(jet_regular (m := 1) w (L.contDiff.contDiffAt.comp _ hd)
    (by omega)).differentiableAt (by simp),?_,?_⟩
  · intro i hi
    have hi' := hi.resolve_right (not_not.mpr hz)
    exact (bounded_jet L hd (by simp [Ne.symm hi',hw.2 rfl] : 0 ∉ i :: w)
      (by simp; omega) h₁).trans (le_add_of_nonneg_right hq)
  intro _ ho
  have hl := (mul_le_mul_of_nonneg_left (sumSq_mono (Nat.le_succ k) _ _)
    (mag_nonneg ..)).trans (h₂ ho)
  exact (bounded_normal L hd (hw.2 rfl) hk (work_annular hh ho) hl).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp) (by positivity))

end Vacuum.Cap.Fringe
