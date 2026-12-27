module

public import Vacuum.Geometry.AngularGauss
public import Vacuum.Geometry.WedgeRecovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Comparison with the unweighted curvature integral on the unit
square. The mixed norms are on the original physical chart and
descend to its portion by monotonicity, without a cutoff derivative.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

open Calc MeasureTheory Set Filter Shell

variable {M : Lorentz} {E : Tetrad} {n : ℕ} {K : Set Vec}
  {μ ν : Measure Vec} {D ε : ℝ}

namespace Calc.RecoveryNorms

theorem curvature_pos (h : RecoveryNorms n M E μ K D ε) :
    0 ≤ᵐ[μ] curvatureSum n (W M E) := by
  obtain ⟨_,_,_,_,ha⟩ := h.mixed
  exact ha.mono fun _ hx => curvatureSum_nonneg _ _ hx.1.point.annulus

theorem thin (h : RecoveryNorms n M E μ K D ε) (hle : ν ≤ μ) :
    RecoveryNorms n M E ν K D ε := by
  refine ⟨h.nonneg,h.region.filter_mono (ae_mono hle),hle.trans h.volume_le,
    h.curvature.mono_measure hle,(integral_mono_measure hle h.curvature_pos h.curvature).trans
      h.curvature_le,h.incoming.mono_measure hle,
    (integral_mono_measure hle (Eventually.of_forall (angularSum_nonneg n (Bm M E)))
      h.incoming).trans h.incoming_le,?_⟩
  obtain ⟨G,F,hg,hf,he⟩ := h.mixed
  exact ⟨G,F,hg,hf,he.filter_mono (ae_mono hle)⟩

end Calc.RecoveryNorms

namespace Round

def unitSquare : Set Vec := angles ⁻¹' disk

theorem unitSquare_measurable : MeasurableSet unitSquare :=
  disk_measurable.preimage angles.continuous.measurable

theorem portion_lower {f : Vec → ℝ} (hi : Integrable f μ) (hp : 0 ≤ᵐ[μ] f) :
    Real.smoothTransition (2/9) * (∫ x in unitSquare, f x ∂μ) ≤ ∫ x, f x ∂portion μ := by
  rw [portion_integral,← integral_indicator unitSquare_measurable,← integral_const_mul]
  apply integral_mono_ae ((hi.indicator unitSquare_measurable).const_mul _) (portion_integrable hi)
  filter_upwards [hp] with x hx
  by_cases hm : x ∈ unitSquare
  · rw [indicator_of_mem hm]
    exact mul_le_mul_of_nonneg_right (partition_bound hm) hx
  · rw [indicator_of_notMem hm,mul_zero]
    exact mul_nonneg (partition_range x).1 hx

theorem portion_estimate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) (hD : 0 ≤ D) :
    ∃ δ H A : ℝ, 0 < δ ∧ 1 ≤ H ∧ 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad}
      {S : Set Vec} {ε : ℝ},
      SmoothPiece M E n S → RecoveryNorms n M E (M.volumeOn S) K D ε → ε ≤ δ →
      ∀ C : Cutoff, (∫ x, M.divergence (hierarchy n C M E) x ∂portion (M.volumeOn S)) +
        C.μ/(256*H) * rawBulk n M E ((M.volumeOn S).restrict unitSquare) ≤ A * ε^4 := by
  obtain ⟨B,hB,hb⟩ := recovered_shell n hc hk hD
  obtain ⟨A,hA,ha⟩ := hierarchy_integral n hc hk hD
  obtain ⟨H,hH,hh⟩ := comparison_integral n hc hk
  have hp : 0 < B := by linarith
  have ht : 0 < H := by linarith
  have hc' := partition_base
  refine ⟨1/32768/B,H/Real.smoothTransition (2/9),A*B^4,by positivity,
    (le_div_iff₀ hc').mpr (by rw [one_mul]; exact (Real.smoothTransition.le_one _).trans hH),
    by positivity,?_⟩
  intro M E S ε h hn he C
  have hs := hb (hn.thin (portion_le _)) ((le_div_iff₀' hp).mp he)
  have hi := (h.hierarchy_integrable C).mono_measure (portion_le _)
  have hj := ha hs C hi
  have hm := C.size.1
  have hv := mul_le_mul_of_nonneg_left (portion_lower hn.curvature hn.curvature_pos)
    (show 0 ≤ C.μ/(256*H) by positivity)
  have hd := hv.trans (hh hs C)
  refine le_trans (add_le_add le_rfl (le_trans (le_of_eq ?_) hd)) (hj.trans_eq ?_)
  · unfold rawBulk
    field_simp
  · ring

end Round
end Vacuum.Geometry.Spin.Spherical
