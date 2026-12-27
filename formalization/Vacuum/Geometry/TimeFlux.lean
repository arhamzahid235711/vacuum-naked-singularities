module

public import Vacuum.Geometry.HierarchyMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Flux on the actual t=u+v slice in the signed coordinates. The
quantitative tilt estimates follow from the low geometric assumptions.
The end result contains no unknown chart derivative constants.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

def time : Covec := coord 0 + coord 1

def timeFlux (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  time (hierarchy n C M E x)

variable {K : Set Vec} {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {ε : ℝ}

theorem time_frame (h : ClassicalAt M E n x)
    (hg : GeometrySmall (low n) M E x ε) (he : ε ≤ 1/16) :
    time (E 0 x) = 1 ∧ |time (E 1 x)-1| ≤ 1/8 ∧
    |time (E 2 x)| ≤ 1/8 ∧ |time (E 3 x)| ≤ 1/8 := by
  have ht (i : Slot) (hi : i ≠ 0) : |E i x 0| ≤ 1/8 := by
    have hv := hg.shift i hi
    simp only [D,ContinuousLinearMap.fderiv,coord_apply] at hv
    linarith only [hv,he,mul_le_mul_of_nonneg_left h.annulus.band.unit hg.nonneg]
  have hp (i : Slot) := (h.chart h.off).v_normal i
  simp only [D,ContinuousLinearMap.fderiv,coord_apply] at hp
  have h₁ : E 1 x 1 = 1 := by simp [hp,normalGram]
  have h₂ : E 2 x 1 = 0 := by simp [hp,normalGram]
  have h₃ : E 3 x 1 = 0 := by simp [hp,normalGram]
  have hh (v : Vec) : time v = v 0 + v 1 := rfl
  simp only [hh,h.incoming,h₁,h₂,h₃,add_sub_cancel_right,add_zero]
  exact ⟨by simp,ht 1 (by decide),ht 2 (by decide),ht 3 (by decide)⟩

theorem time_mass (h : ClassicalAt M E n x)
    (hg : GeometrySmall (low n) M E x ε) (he : ε ≤ 1/16) (C : Cutoff) :
    (1/2) * hierarchyMass n C M E x ≤ timeFlux n C M E x ∧
    timeFlux n C M E x ≤ 2 * hierarchyMass n C M E x := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := time_frame h hg he
  have ht (a : ℝ) (ha : |a| ≤ 1/8) : a^2 ≤ 1/64 := by
    nlinarith [sq_abs a,abs_nonneg a]
  have hc := ht _ h₂
  have hd := ht _ h₃
  rw [abs_le] at h₁
  constructor
  · apply hierarchy_lower h.toNormalizedAt C n time (1/2) (by linarith) (by linarith)
    rw [h₀]
    linarith
  · apply hierarchy_upper h.toNormalizedAt C n time 2 (by linarith) (by linarith)
    rw [h₀]
    linarith

theorem time_comparison (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec} {ε : ℝ},
      x ∈ K → ClassicalAt M E n x → 0 ≤ ε → ε ≤ 1/16 →
      geometrySum (low n) M E x ≤ ε^2 → ∀ C : Cutoff,
      C.μ * fieldSum n (W M E) x ≤ A * timeFlux n C M E x ∧
      timeFlux n C M E x ≤ A * (fieldSum n (W M E) x + sumSq n (correction M E) x) := by
  obtain ⟨B,hB,hb⟩ := mass_comparison n hc hk
  refine ⟨2*B,by linarith,?_⟩
  intro M E x ε hx h hn he hg C
  obtain ⟨hl,hu⟩ := hb hx h C
  obtain ⟨hl',hu'⟩ := time_mass h ⟨h.annulus,hn,hg⟩ he C
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left hl' (zero_le_one.trans hB)]
  · linarith only [hu,hu']

end Vacuum.Geometry.Spin.Spherical.Calc
