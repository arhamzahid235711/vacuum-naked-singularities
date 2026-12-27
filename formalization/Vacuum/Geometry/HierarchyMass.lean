module

public import Vacuum.Geometry.TiltedFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two-sided comparison of the unboosted physical hierarchy mass with
the ordinary conormal square sums. This estimates a spacelike trace,
so no negative power multiplies W₂, W₃ or W₄.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

def correctionSum (n : ℕ) (P : Scalar) (x : Vec) :=
  ∑ I ∈ through n, normSq (scalarWord (modes I) P x)

variable {K : Set Vec} {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ}

theorem correction_sum (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ P x, x ∈ K → ContDiffAt ℝ n P x →
      correctionSum n P x ≤ A * sumSq n P x := by
  choose C hC he using fun I => scalar.graded_estimate (scalar_bound (modes I)) hc hk
  refine ⟨∑ I ∈ through n, C I,Finset.sum_nonneg (fun _ _ => hC _),?_⟩
  intro P x hx hp
  rw [correctionSum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro I hi
  have hr : scalar.regular (modes I).length P x :=
    fun _ => hp.of_le (Nat.cast_le.mpr (modes_le hi))
  apply le_trans _ (mul_le_mul_of_nonneg_left (sumSq_mono (modes_le hi) P x) (hC I))
  simpa [Inputs.graded,scalar] using he I P x hx hr

theorem mass_bounds (n : ℕ) (M : Lorentz) (E : Tetrad) (C : Cutoff) (hx : Annular x) :
    x 1 * (C.μ/2 * Inverse.total (equationWeight (x 0/x 1)) n (W M E) x) ≤
      hierarchyMass n C M E x ∧
    hierarchyMass n C M E x ≤
      x 1 * (18 * (Inverse.total (equationWeight (x 0/x 1)) n (W M E) x +
        correctionSum n (correction M E) x)) := by
  have hh (I : Index) := unitMass_bounds C hx.band
    (curvatureWord (modes I) M E x) (correctionWord (modes I) M E x)
  simp only [hierarchyMass,pairMass_eq,Inverse.total,correctionSum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro I _
    rw [← Finset.mul_sum,← Finset.mul_sum]
    have ht := (hh I).1
    rw [face_eq] at ht
    exact mul_le_mul_of_nonneg_left ht hx.inside.2.le
  · apply Finset.sum_le_sum
    intro I _
    have ht := (hh I).2
    rw [face_eq] at ht
    exact mul_le_mul_of_nonneg_left ht hx.inside.2.le

theorem mass_comparison (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec},
      x ∈ K → ClassicalAt M E n x → ∀ C : Cutoff,
      C.μ * fieldSum n (W M E) x ≤ A * hierarchyMass n C M E x ∧
      hierarchyMass n C M E x ≤
        A * (fieldSum n (W M E) x + sumSq n (correction M E) x) := by
  obtain ⟨B,hB,hb⟩ := Inverse.backward n hc hk
  obtain ⟨D,hD,hd⟩ := Inverse.forward n hc hk
  obtain ⟨T,hT,ht⟩ := correction_sum n hc hk
  let A := 1 + 2*B + 36*(D+T)
  refine ⟨A,by unfold A; linarith,?_⟩
  intro M E x hx h C
  have ha := h.annulus
  have hw := equation_allowed ha.band
  have hr := h.W_reg.of_le (Nat.cast_le.mpr (Nat.le_succ n))
  have hp := (show ContDiffAt ℝ (↑(n+1:ℕ)) _ x from h.P_reg).of_le (Nat.cast_le.mpr (Nat.le_succ n))
  have hl := hb _ _ hx hr ha _ hw
  have hu := hd _ _ hx hr ha _ hw
  have hs := ht _ _ hx hp
  obtain ⟨hm,hv⟩ := mass_bounds n M E C ha
  have hi : 0 ≤ Inverse.total (equationWeight (x 0/x 1)) n (W M E) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw.nonneg i.val) (normSq_nonneg _)
  have hj : 0 ≤ correctionSum n (correction M E) x :=
    Finset.sum_nonneg fun _ _ => normSq_nonneg _
  have hf := fieldSum_nonneg n (W M E) ha
  have hg := sumSq_nonneg n (correction M E) x
  have hz := C.size.1
  have hn := mul_nonneg (div_nonneg hz.le (by norm_num : (0:ℝ) ≤ 2)) hi
  have hq := (le_mul_of_one_le_left hn ha.scale.1).trans hm
  have hm' := hn.trans hq
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right (show 2*B ≤ A by unfold A; linarith) hm')
    unfold fieldSum
    linarith only [mul_le_mul_of_nonneg_left hl hz.le,mul_le_mul_of_nonneg_left hq hB]
  · have hv' := hv.trans (mul_le_mul_of_nonneg_right ha.scale.2
      (mul_nonneg (by norm_num) (add_nonneg hi hj)))
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 36*(D+T) ≤ A by unfold A; linarith)
      (add_nonneg hf hg))
    unfold fieldSum at *
    linarith only [hv',hu,hs,mul_nonneg hD hg,mul_nonneg hT hf]

end Vacuum.Geometry.Spin.Spherical.Calc
