module

public import Vacuum.Geometry.TraceLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The (U1) estimates on each normalized incoming shell from the
two high quantities alone. The signed front is included in every
value estimate and avoided only in the weighted derivative.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.U1

open MeasureTheory RatioBand Set Round Filter Shell
open scoped Topology

def threshold (k : ℕ) := 1 / (1 + geometryCost (k+2))

theorem threshold_pos (k : ℕ) : 0 < threshold k := by
  have hh := geometryCost_nonneg (k+2)
  unfold threshold
  positivity

theorem threshold_le (k : ℕ) {B : ℝ} (hp : 0 ≤ B) (hh : B ≤ threshold k) :
    geometryCost (k+2)*B^2 ≤ 1 := by
  have hg := geometryCost_nonneg (k+2)
  have he := (le_div_iff₀' (by positivity : 0 < 1 + geometryCost (k+2))).mp hh
  have ht : B ≤ 1 := by linarith only [he,mul_nonneg hg hp]
  rw [sq,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg hg hp) ht).trans (by linarith only [he,hp])

theorem uniform (k : ℕ) (t : U1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {M : Lorentz} {E : Tetrad} {a b B : ℝ},
      SmoothPiece M E n (RatioBand.strip a b) →
      M.IsVacuum → (∀ y ∈ RatioBand.strip a b, ∀ᶠ z in 𝓝 y, E 0 z = axis 0) →
      -1 ≤ a → a ≤ -(1/2) → 0 ≤ b → b ≤ 1/3 → k+5 ≤ n →
      (∫ x in RatioBand.strip a b, curvatureSum n (W M E) x) ≤ B^2 →
      Attains (RatioBand.strip a b) (geometrySum n M E) (B^2) →
      0 ≤ B → B ≤ threshold k →
      ∀ x ∈ RatioBand.strip a b, sumSq k (t.deviation M E) x ≤ C*B^2 ∧
        (x 0 ≠ 0 → weightedSum k (2/3) (normal (t.deviation M E)) x ≤ C*B^2) := by
  obtain ⟨A,hA,ha'⟩ := t.weighted k
  obtain ⟨D,hD,hd⟩ := weighted_recovery (k+1)
  let K := A*(2*geometryCost (k+2)+2*D)
  have hg := geometryCost_nonneg (k+2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hC := crossRate_nonneg k
  refine ⟨(4+4*crossRate k)*K,by positivity,?_⟩
  intro n M E a b B h hv hf ha hu ht hb hk he hm hB hs x hx
  have hr := h.annular_chart hv hf
  have h₀ := threshold_le k hB hs
  have hlow := hd h hr ha hu ht hb hk (sq_nonneg _) (sq_nonneg _) he hm h₀
  have hw : ∀ y ∈ RatioBand.strip a b, y 0 ≠ 0 →
      weightedSum k (1/3) (t.deviation M E) y +
      weightedSum k (2/3) (normal (t.deviation M E)) y ≤ K*B^2 := by
    intro y hy hn
    have hh := geometry_sobolev hr hm (by linarith) hk hy hn (k:=k+2)
    have hh' := (geometrySum_mono (Nat.le_succ (k+1)) M E y).trans hh
    apply (ha' ((hr y hy hn).weaken (by omega)) (RatioBand.subset ha hb hy)
      (hh'.trans h₀)).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)) (hlow _ hy hn)) hA).trans_eq
    unfold K
    ring
  rw [mul_assoc]
  have hp := mul_nonneg hK (sq_nonneg B)
  refine ⟨(t.domain h (by omega)).trace_value ha hu hb hx hp hw,fun hn => ?_⟩
  apply ((le_add_of_nonneg_left (weightedSum_nonneg ..)).trans (hw _ hx hn)).trans
  exact le_mul_of_one_le_left hp (by linarith)

end Vacuum.Geometry.Spin.Spherical.Calc.U1
