module

public import Vacuum.Geometry.TraceJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Absolute conormal and transverse derivative bounds on the actual
trace fields. The smooth polar reference is restored only after
estimating each measured deviation.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Filter Set MeasureTheory Shell Complex
open scoped Topology ContDiff

theorem coeff.normal {f : Scalar} (hf : coeff f) : coeff (Calc.normal f) :=
  fun x hx => D_regular _ (hf x hx) (by simp)

theorem normal_sum {f g : Scalar} {x : Vec} {k : ℕ}
    (hf : ContDiffAt ℝ (↑(k+1:ℕ)) f x) (hg : coeff g) (hx : x ∈ patch) :
    sumSq k (normal (fun y => f y + g y)) x ≤
      2 * sumSq k (normal f) x + 2 * sumSq k (normal g) x := by
  have he : normal (fun y => f y + g y) =ᶠ[𝓝 x] fun y => normal f y + normal g y := by
    filter_upwards [hf.eventually (Inputs.finite _),patch_open.eventually_mem hx] with y hy hu
    exact D_add _ (hy.differentiableAt (by simp)) ((hg y hu).differentiableAt (by simp))
  rw [sumSq_congr he]
  exact sumSq_add (normal_reg hf (by omega)) ((hg.normal x hx).of_le (by simp))

theorem U1.absolute (k : ℕ) (t : U1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ} {M : Lorentz} {E : Tetrad} {a b B : ℝ},
      SmoothPiece M E n (RatioBand.strip a b) →
      M.IsVacuum → (∀ y ∈ RatioBand.strip a b, ∀ᶠ z in 𝓝 y, E 0 z = axis 0) →
      -1 ≤ a → a ≤ -(1/2) → 0 ≤ b → b ≤ 1/3 → k+5 ≤ n →
      (∫ x in RatioBand.strip a b, curvatureSum n (W M E) x) ≤ B^2 →
      Attains (RatioBand.strip a b) (geometrySum n M E) (B^2) →
      0 ≤ B → B ≤ threshold k →
      ∀ x ∈ RatioBand.strip a b, sumSq k (t.value M E) x ≤ A ∧
        (x 0 ≠ 0 → weightedSum k (2/3) (normal (t.value M E)) x ≤ A) := by
  obtain ⟨C,hC,hc⟩ := t.uniform k
  obtain ⟨D,hD,hd⟩ := t.reference_coeff.bounded k
    (RatioBand.compact (-1) (1/3)) RatioBand.included
  obtain ⟨L,hL,hl⟩ := t.reference_coeff.normal.bounded k
    (RatioBand.compact (-1) (1/3)) RatioBand.included
  refine ⟨2*(C*threshold k ^ 2) + 2*D + 2*L,by positivity,?_⟩
  intro n M E a b B h hv hf ha hu ht hb hk he hm hB hs x hx
  have hy := RatioBand.subset ha hb hx
  have hr := (h.reserve hx).weaken (show k ≤ n by omega)
  obtain ⟨h₁,h₂⟩ := hc h hv hf ha hu ht hb hk he hm hB hs x hx
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hs 2) hC
  rw [t.recover M E]
  constructor
  · apply (sumSq_add ((t.deviation_regular hr).of_le (Nat.cast_le.mpr (Nat.le_succ _)))
      ((t.reference_coeff _ hr.patch_mem).of_le (by simp))).trans
    linarith only [h₁,hh,hd _ hy,hL]
  intro hn
  have hw : mag (2/3) x ≤ 1 :=
    (mag_anti (RatioBand.annulus hy hn) (by norm_num)).trans_eq (mag_zero _)
  have hh' := (mul_le_of_le_one_left (sumSq_nonneg ..) hw).trans (hl _ hy)
  apply (mul_le_mul_of_nonneg_left
    (normal_sum (t.deviation_regular hr) t.reference_coeff hr.patch_mem)
    (mag_nonneg (2/3) x)).trans
  have h₂' := h₂ hn
  unfold weightedSum at h₂'
  linarith only [hh,h₂',hh',hD]

end Vacuum.Geometry.Spin.Spherical.Calc
