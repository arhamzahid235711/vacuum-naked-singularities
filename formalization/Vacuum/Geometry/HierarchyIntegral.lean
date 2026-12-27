module

public import Vacuum.Geometry.ShellHierarchy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Estimate (12) for the sum of all the words. The order n, the chart
and a fixed density comparison are chosen before the metric, frame,
region and amplitude. Integrability of the divergence will be proved
for the regular patch application.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set Filter Shell

variable {n k : ℕ} {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {K : Set Vec}
    {D B ε : ℝ} {x : Vec} {G : Vec → ℝ} {F : ℝ → ℝ → ℝ}

theorem majorant_mono (hk : k ≤ n) (M : Lorentz) (E : Tetrad)
    (hx : Annular x) (B ε : ℝ) (G : Vec → ℝ) (F : ℝ → ℝ → ℝ) :
    majorant k B ε M E G F x ≤ majorant n B ε M E G F x :=
  add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (curvatureSum_mono hk _ hx) (sq_nonneg _)) le_rfl)
    (by positivity)) (mul_le_mul_of_nonneg_left (derivativeInput_mono hk _ _ _) (sq_nonneg _))

theorem hierarchy_point (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec}
      {G : Vec → ℝ} {F : ℝ → ℝ → ℝ} {ε B : ℝ},
      x ∈ K → LowAt n M E x G F ε → 0 ≤ ε → ε ≤ 1/32768 → 2 ≤ B →
      |speed x| ≤ B/2-1 → ∀ C : Cutoff,
      M.divergence (hierarchy n C M E) x + C.μ/256 * hierarchyDensity n M E x ≤
        A * majorant n B ε M E G F x := by
  choose A hA ha using fun I => nonlinear_shell (modes I) hc hk
  refine ⟨∑ I ∈ through n, A I,Finset.sum_nonneg (fun _ _ => hA _),?_⟩
  intro M E x G F ε B hx h hn he hb hr C
  rw [h.point.hierarchy_div,hierarchyDensity,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro I hi
  have hl := modes_le hi
  have hs := h.weaken hl
  obtain ⟨hm,hh,hv,hu,hp⟩ := hs.geometry hn he hb hr
  exact (ha I hx hs.point hm hh hv hu hp C).trans (mul_le_mul_of_nonneg_left
    ((hs.shell B).trans (majorant_mono hl _ _ h.point.annulus _ _ _ _)) (hA I))

theorem ShellNorms.hierarchy_integrable (h : ShellNorms n M E ν K D ε)
    (hc : IsCompact K) (hk : K ⊆ patch) : Integrable (hierarchyDensity n M E) ν :=
  integrable_finsetSum (through n) (f:=fun I => wordDensity (modes I) M E)
    fun _ hi => (h.weaken (modes_le hi)).density_integrable hc hk

theorem hierarchy_integral (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {ν : Measure Vec} {ε : ℝ},
      ShellNorms n M E ν K D ε → ∀ C : Cutoff,
      Integrable (M.divergence (hierarchy n C M E)) ν →
      (∫ x, M.divergence (hierarchy n C M E) x ∂ν) +
        (C.μ/256) * (∫ x, hierarchyDensity n M E x ∂ν) ≤ A * ε^4 := by
  obtain ⟨B,hB,hb⟩ := cutoff_bound hc hk
  obtain ⟨A,hA,ha⟩ := hierarchy_point n hc hk
  refine ⟨A*majorantFactor B D,mul_nonneg hA (majorantFactor_nonneg B hD),?_⟩
  intro M E ν ε h C hd
  obtain ⟨G,F,hg,hf,ht⟩ := h.mixed
  obtain ⟨hi,he⟩ := h.majorant_le hD hg hf B
  have hu := h.hierarchy_integrable hc hk
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left he hA)
  rw [← integral_const_mul,← integral_add hd (hu.const_mul _),← integral_const_mul]
  apply integral_mono_ae (hd.add (hu.const_mul _)) (hi.const_mul _)
  filter_upwards [h.region,ht] with x hx hy
  exact ha hx hy h.nonneg h.small hB (hb x hx) C

end Vacuum.Geometry.Spin.Spherical.Calc
