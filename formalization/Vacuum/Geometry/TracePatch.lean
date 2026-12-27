module

public import Vacuum.Geometry.TraceAbsolute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Direct transfer to the coordinate compactness theorem. The
approximating sequences satisfy the mixed radial condition in
Cap.Patch on each open tile of the two angular domains, including
at points where the incoming affine coordinate vanishes.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Filter Set MeasureTheory Shell Complex
open scoped Topology

variable {A : ℝ} {k : ℕ} {f : Scalar} {x : Vec} {w : List Slot}

theorem bounded_jet (L : ℂ →L[ℝ] ℝ) (hf : ContDiffAt ℝ k f x)
    (hw : 0 ∉ w) (hi : w.length ≤ k) (he : sumSq k f x ≤ A) :
    |Cap.jet w (L ∘ f) x| ≤ ‖L‖*Real.sqrt A := by
  rw [jet_tangent L hf hw hi,← Real.norm_eq_abs]
  apply (L.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [← normSq_eq_norm_sq]
  exact (sumSq_ge hi _ _).trans he

theorem bounded_normal (L : ℂ →L[ℝ] ℝ) (hf : ContDiffAt ℝ (↑(k+1:ℕ)) f x)
    (hw : 0 ∉ w) (hi : w.length ≤ k) (hx : Annular x)
    (he : weightedSum k (2/3) (normal f) x ≤ A) :
    |D (axis 0) (Cap.jet w (L ∘ f)) x| ≤
      (‖L‖ * (2*Real.sqrt (4^k*A))) * (1+|x 0|^(-1/3:ℝ)) := by
  rw [jet_normal L hf hw (Nat.lt_succ_of_le hi),← Real.norm_eq_abs]
  apply (L.le_opNorm _).trans
  rw [mul_assoc ‖L‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply normal_point hx
  apply (mul_le_mul_of_nonneg_left (normal_word_le hf hi) (mag_nonneg (2/3) x)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem U1.extract {k n : ℕ} {M : ℕ → Lorentz} {E : ℕ → Tetrad} {a b B : ℝ} {U : Set Vec}
    (t : U1) (L : ℂ →L[ℝ] ℝ)
    (ho : IsOpen U) (hu : U ⊆ RatioBand.strip a b)
    (ha : -1 ≤ a) (hl : a ≤ -(1/2)) (hr : 0 ≤ b) (hb : b ≤ 1/3) (hk : k+6 ≤ n)
    (hB : 0 ≤ B) (hs : B ≤ threshold (k+1))
    (h : ∀ᶠ j in atTop, SmoothPiece (M j) (E j) n (RatioBand.strip a b) ∧
      (M j).IsVacuum ∧ (∀ y ∈ RatioBand.strip a b, ∀ᶠ z in 𝓝 y, E j 0 z = axis 0) ∧
      (∫ x in RatioBand.strip a b, curvatureSum n (W (M j) (E j)) x) ≤ B^2 ∧
      Attains (RatioBand.strip a b) (geometrySum n (M j) (E j)) (B^2)) :
    Cap.Patch true k (fun j => L ∘ t.value (M j) (E j)) U := by
  obtain ⟨A,hA,he⟩ := t.absolute (k+1)
  refine ⟨ho,?_,?_⟩
  · filter_upwards [h] with j hj x hx
    exact L.contDiff.contDiffAt.comp _
      (t.regular ((hj.1.reserve (hu hx)).weaken (by omega)))
  intro w hw
  have hq := hw.2 rfl
  have ht := hw.1
  let P := ‖L‖*Real.sqrt A
  let Q := ‖L‖ * (2*Real.sqrt (4^k*A))
  refine ⟨P+Q,by unfold P Q; positivity,?_⟩
  filter_upwards [h] with j hj x hx
  obtain ⟨hm,hv,hf,hc,hg⟩ := hj
  obtain ⟨h₁,h₂⟩ := he hm hv hf ha hl hr hb hk hc hg hB hs _ (hu hx)
  have hd := t.regular ((hm.reserve (hu hx)).weaken (show k ≤ n by omega))
  have hp : P ≤ P+Q := le_add_of_nonneg_right (by unfold Q; positivity)
  refine ⟨(bounded_jet L hd hq (by omega) h₁).trans hp,?_,?_⟩
  · intro i hi
    exact (bounded_jet L hd (by simp [Ne.symm (hi rfl),hq]) (by simp; omega) h₁).trans hp
  intro _ hn
  have hl' := (mul_le_mul_of_nonneg_left (sumSq_mono (Nat.le_succ k) _ _) (mag_nonneg ..)).trans
    (h₂ hn)
  have hx' := RatioBand.annulus (RatioBand.subset ha hb (hu hx)) hn
  exact (bounded_normal L hd hq ht hx' hl').trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by unfold P; positivity)) (by positivity))

end Vacuum.Geometry.Spin.Spherical.Calc
