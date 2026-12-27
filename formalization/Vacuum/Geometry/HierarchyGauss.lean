module

public import Vacuum.Geometry.WordRegular
import Mathlib.Tactic.Ring

/-!
Oriented integral form of (12), with all derivative orders and no
integrability assumption on the divergence. The region may touch
u=0. The signed patch estimates admit different regular extensions
on the two sides.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Filter MeasureTheory Shell

def bulkIntegral (n : ℕ) (M : Lorentz) (E : Tetrad) (a b : Vec) :=
  ∫ x, hierarchyDensity n M E x ∂M.volumeOn (Icc a b)

variable {n : ℕ} {M : Lorentz} {E : Tetrad} {a b x : Vec}
    {ν : Measure Vec} {K : Set Vec} {D ε : ℝ}

namespace SmoothBox

variable (h : SmoothBox M E n a b)
include h

theorem hierarchy_cont (C : Cutoff) : ContinuousOn (hierarchy n C M E) (Icc a b) := by
  intro x hx
  unfold ContinuousWithinAt hierarchy
  exact tendsto_finsetSum (through n) fun _ hi => (h.weaken (modes_le hi)).word_cont C x hx

theorem hierarchy_diff (C : Cutoff) (hx : x ∈ Icc a b) (hn : x 0 ≠ 0) :
    DifferentiableAt ℝ (hierarchy n C M E) x :=
  DifferentiableAt.fun_sum fun _ hi => (h.weaken (modes_le hi)).word_diff C hx hn

theorem flat_integrable (C : Cutoff) :
    IntegrableOn (M.divergence (hierarchy n C M E)) (Icc a b) volume := by
  have hi := integrable_finsetSum (μ:=volume.restrict (Icc a b)) (through n)
    (f:=fun I => M.divergence (wordCurrent (modes I) C M E))
    (fun I hi => (h.weaken (modes_le hi)).word_integrable C)
  have hn : ∀ᵐ x ∂volume.restrict (Icc a b), x 0 ≠ 0 := by
    apply ae_restrict_of_ae
    rw [volume_pi]
    exact Measure.ae_eval_ne _ _ _
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc,hn] with x hx hu
  exact (M.div_sum (X:=fun I => wordCurrent (modes I) C M E)
    (fun _ hi => (h.weaken (modes_le hi)).word_diff C hx hu)).symm

theorem hierarchy_integrable (C : Cutoff) :
    Integrable (M.divergence (hierarchy n C M E)) (M.volumeOn (Icc a b)) :=
  h.to_physical (h.flat_integrable C)

theorem hierarchy_regular (C : Cutoff) (hs : b 0 ≤ 0 ∨ 0 ≤ a 0) :
    M.RegularCurrent (hierarchy n C M E) a b :=
  ⟨h.ordered,h.domain,hs,h.hierarchy_cont C,fun _ => h.hierarchy_diff C,h.hierarchy_integrable C⟩

end SmoothBox

theorem subregion_estimate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {a b : Vec} {ν : Measure Vec} {ε : ℝ},
      SmoothBox M E n a b → ν ≤ ENNReal.ofReal D • volume.restrict (Icc a b) →
      ShellNorms n M E ν K D ε → ∀ C : Cutoff,
      (∫ x, M.divergence (hierarchy n C M E) x ∂ν) +
        (C.μ/256) * (∫ x, hierarchyDensity n M E x ∂ν) ≤ A * ε^4 := by
  obtain ⟨A,hA,he⟩ := hierarchy_integral n hc hk hD
  refine ⟨A,hA,?_⟩
  intro M E a b ν ε hm hv h C
  exact he h C (((hm.flat_integrable C).smul_measure ENNReal.ofReal_ne_top).mono_measure hv)

theorem box_estimate (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {a b : Vec} {ε : ℝ},
      SmoothBox M E n a b → (b 0 ≤ 0 ∨ 0 ≤ a 0) →
      ShellNorms n M E (M.volumeOn (Icc a b)) K D ε → ∀ C : Cutoff,
      M.netFlux (hierarchy n C M E) a b + (C.μ/256) * bulkIntegral n M E a b ≤ A * ε^4 := by
  obtain ⟨A,hA,he⟩ := hierarchy_integral n hc hk hD
  refine ⟨A,hA,?_⟩
  intro M E a b ε hm hs h C
  rw [← (hm.hierarchy_regular C hs).gauss]
  exact he h C (hm.hierarchy_integrable C)

end Vacuum.Geometry.Spin.Spherical.Calc
