module

public import Vacuum.Fixed.CurlInteraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear high-order bounds in the two curl rows
-/

@[expose] public section
noncomputable section
open Set
namespace Vacuum.Fixed.Zonal

def oneLess (x : Coeff) := lower 0 (potential x)

theorem lower_norm (m : ℕ) (v : Coeff) : ‖lower m v‖ ≤ ‖v‖ := by
  unfold lower
  exact (norm_diag_le _ _ _ _ _).trans_eq (one_mul _)

theorem oneLess_bound (x : Coeff) : ‖oneLess x‖ ≤ 7/6 * ‖x‖ :=
  (lower_norm _ _).trans (potential_bound x)

variable {k : ℕ} {g : Profile} {z : Twist} {c x : Coeff}

theorem Target.approx_potential (h : Target k x z) (hk : 7 ≤ k) :
    Approx (partialSeries (k+3) 1 (oneLess x)) z.b ∧
    Approx (partialSeries (k+3) 2 (oneLess x)) z.b₁ ∧
    Approx (partialSeries (k+3) 3 (oneLess x)) z.b₂ := by
  have he := h.recover hk
  obtain ⟨h₁,h₂,_⟩ := h.regular.jets (synth_regular hk x) he
  dsimp [synthTwist] at he h₁ h₂
  rw [show k+4 = k+3+1 by omega,series_lower] at he h₁ h₂
  exact ⟨(approx_series (by omega) _).congr_value he.symm,
    (approx_series (by omega) _).congr_value h₁.symm,
    (approx_series (by omega) _).congr_value h₂.symm⟩

theorem Profile.Regular.approx_jets (h : g.Regular) (hg : g.Even)
    (hc : Represents (k+2) c g.φ) (hk : 7 ≤ k) :
    Approx (partialSeries (k+2) 1 c) g.φ₁ ∧
    Approx (partialSeries (k+2) 2 c) g.φ₂ := by
  obtain ⟨_,h₁,h₂⟩ := h.recovery hg hc (by omega)
  exact ⟨(approx_series (by omega) _).congr_value h₁.symm,
    (approx_series (by omega) _).congr_value h₂.symm⟩

def pairBudget (k : ℕ) (C : ℝ) := productBound k C * (7/6)

theorem pairBudget_nonneg (k : ℕ) {C : ℝ} (h : 0 ≤ C) : 0 ≤ pairBudget k C :=
  mul_nonneg (productBound_nonneg _ h) (by norm_num)

theorem pairBudget_bound (k : ℕ) {C : ℝ} (hc : 0 ≤ C) (c x : Coeff) :
    productBound k C * (‖c‖*‖oneLess x‖) ≤ pairBudget k C * ‖c‖ * ‖x‖ := by
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (oneLess_bound x)
    (norm_nonneg c)) (productBound_nonneg k hc)).trans
  unfold pairBudget
  exact le_of_eq (by ring)

theorem profile_gradient (h : g.Regular) (hg : g.Even)
    (hc : Represents (k+2) c g.φ) (hz : Target k x z) (hk : 7 ≤ k) :
    Estimate (k+1) (crossA g z) (pairBudget (k+1) 7 * ‖c‖ * ‖x‖) := by
  have ha := (h.approx_jets hg hc hk).1
  have hb := (hz.approx_potential hk).1
  have hv : Approx (partialSeries (k+2) 1 (lower 0 (oneLess x))) z.b := by
    have he : EqOn (series (k+3) 1 (oneLess x)) z.b heights :=
      fun t ht => tendsto_nhds_unique ((series_limit (by omega) _).tendsto_at ht)
        (hb.limit.tendsto_at ht)
    rw [show k+3 = k+2+1 by omega,series_lower] at he
    exact (approx_series (by omega) _).congr_value he
  have hu := grad_multiplier.estimate order_grad (k := k+1) (by omega)
    (approx_crossA ha hv) (cross_even h hg hz.regular hz.odd).1
  exact hu.mono ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (lower_norm _ _) (norm_nonneg _)) (productBound_nonneg _ (by norm_num : (0:ℝ) ≤ 7))).trans
      (pairBudget_bound _ (by norm_num) _ _))

theorem profile_correction (h : g.Regular) (hg : g.Even)
    (hc : Represents (k+2) c g.φ) (hz : Target k x z) (hk : 7 ≤ k) :
    Estimate k (crossB g z) (pairBudget k 85 * ‖c‖ * ‖x‖) := by
  obtain ⟨h₁,h₂⟩ := h.approx_jets hg hc hk
  obtain ⟨_,j₁,j₂⟩ := hz.approx_potential hk
  exact (curl_multiplier.estimate order_correction (k := k) (by omega)
    (approx_crossB h₁ h₂ j₁ j₂) (cross_even h hg hz.regular hz.odd).2).mono
    (pairBudget_bound _ (by norm_num) _ _)

end Vacuum.Fixed.Zonal
