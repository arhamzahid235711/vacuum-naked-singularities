module

public import Vacuum.Analysis.ScreenSource
public import Vacuum.Analysis.LaunchJet

/-!
# Smooth vacuum shells as inputs to the signed estimate

All hypotheses concern classical fields on a punctured arc, a regular
initial jet, and quantitative control of fields other than the extreme
component. No estimate on its higher derivatives is assumed in the strip.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Real

namespace Vacuum.Extreme
open Commutator Axial

variable {Z : ℝ → Chart} {X A B : Chart → Chart} {f : Chart → Fields}
    {R : Chart → ℝ} {W₀ : Chart → ℂ} {n : ℕ} {a b H σ : ℝ} {z : Chart}

theorem reweight (W₀ : Chart → ℂ) (σ : ℝ) :
    (fun y => (↑(power (1-σ) y) : ℂ) * scaled W₀ y) = unknown σ W₀ := by
  funext y
  simp only [scaled,unknown,power,wScale,Complex.real_smul]

theorem initial_bound (hσ : |1-σ| ≤ 1) (h : JetBound n (scaled W₀) z H) (hz : z.2.1 ≤ 0)
    (hs : σ ≤ 1) : JetBound n (unknown σ W₀) z (2^n * H) := by
  rw [← reweight]
  refine ((weight_bound hσ).mul h).mono ?_
  have hp : power (1-σ) z ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr hs))
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.nonneg hp) (by positivity)

structure Shell (n : ℕ) (Z : ℝ → Chart) (X A B : Chart → Chart) (R : Chart → ℝ)
    (W₀ : Chart → ℂ) (f : Chart → Fields) (a b H : ℝ) : Prop where
  positive : 0 ≤ H
  duration : a ≤ b
  narrow : ∀ s ∈ Icc a b, (Z s).2.1 ≤ 0
  path : ∀ s ∈ Icc a b, HasDerivAt Z (X (Z s)) s
  geometry : ∀ s ∈ Icc a b, ∀ᶠ y in 𝓝 (Z s),
    Realization W₀ f X A B y ∧ (X y).1 = 1 ∧ (X y).2.1 = R y - 1
  regular : ∀ s ∈ Icc a b, ContDiffAt ℝ (n+1 : ℕ) (scaled W₀) (Z s)
  drift : ∀ s ∈ Icc a b, JetBound n X (Z s) H
  spin : ∀ s ∈ Icc a b, JetBound n (regularSpin f) (Z s) H
  screen : ∀ s ∈ Icc a b, ScreenBounds n f A B (Z s) H
  start : JetBound n (scaled W₀) (Z a) H

def budget (n : ℕ) (H : ℝ) :=
  max (2+H+H) (max (2^n * H) (sourceSize n (factorSize n H)))

theorem budget_pos (n : ℕ) (h : 0 ≤ H) : 0 < budget n H :=
  lt_max_of_lt_left (by positivity)

theorem Shell.inputs (h : Shell n Z X A B R W₀ f a b H) (hs : σ ∈ Icc (0:ℝ) (2/3)) :
    Inputs n Z X (mainCoeff σ f R) (lowerSource σ f) (unknown σ W₀)
      a b (-(budget n H)) (budget n H) := by
  have hσ : |1-σ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2]
  have hH := h.positive
  have hc (s : ℝ) (ht : s ∈ Icc a b) :=
    coefficient_bound (R := R) (h.spin s ht) (h.drift s ht) hσ
      ((h.geometry s ht).mono fun _ hy => hy.2.2)
  have hl (s : ℝ) (ht : s ∈ Icc a b) := ((h.screen s ht).factors
    (h.narrow s ht) ((h.geometry s ht).mono fun _ hy => hy.1)).uniform
    (by unfold factorSize; positivity) hs (h.narrow s ht)
  have hb : 2+H+H ≤ budget n H := le_max_left ..
  have hx : H ≤ budget n H := le_trans (by linarith) hb
  refine ⟨hH.trans hx,h.path,?_,?_,fun s ht => ((h.drift s ht).mono hx).size,
    fun s ht => ((hc s ht).mono hb).size,fun s ht =>
      ((hl s ht).mono (le_max_of_le_right (le_max_right ..))).size,?_⟩
  · intro s ht
    apply bianchi_row (h.drift s ht).regular (hc s ht).regular (hl s ht).regular
    · rw [← reweight]
      exact (weight_bound hσ).regular.mul (h.regular s ht)
    exact (h.geometry s ht).mono fun _ hy => ⟨hy.1.bianchi,hy.2⟩
  · intro s ht
    rw [neg_neg]
    exact (Complex.re_le_norm _).trans ((hc s ht).value.trans hb)
  exact ((initial_bound hσ h.start (h.narrow a (left_mem_Icc.mpr h.duration))
    (by linarith [hs.2])).mono (le_max_of_le_right (le_max_left ..))).size

end Vacuum.Extreme
