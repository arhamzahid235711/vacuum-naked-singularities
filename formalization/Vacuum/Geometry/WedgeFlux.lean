module

public import Vacuum.Geometry.RatioBand
public import Vacuum.Geometry.TimeFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Signs and comparability of the actual moving-face fluxes. The
positive s face is timelike and is not discarded. Only the
incoming v-face and the spacelike time or collar faces receive
a positive lower bound.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Shell Set MeasureTheory

def sloped (a : ℝ) : Covec := coord 0 - a • coord 1

variable {M : Lorentz} {E : Tetrad} {x a b : Vec} {n : ℕ} {ε t : ℝ}
    {r : Wedge} {K : Set Vec}

theorem sloped_apply (t : ℝ) (y : Vec) : sloped t y = y 0 - t*y 1 := rfl

theorem normalized_v (h : NormalizedAt M E x) (i : Slot) :
    E i x 1 = -normalGram 0 i / 2 := by
  have he := h.dual.self_of_nhds (E i x)
  rw [h.here.gram] at he
  linear_combination he / 2

theorem v_mass (h : NormalizedAt M E x) (n : ℕ) (C : Cutoff) :
    0 ≤ hierarchy n C M E x 1 ∧
    hierarchy n C M E x 1 ≤ hierarchyMass n C M E x := by
  have h₀ : coord 1 (E 0 x) = 0 := by simp [normalized_v h,normalGram]
  have h₁ : coord 1 (E 1 x) = 1 := by simp [normalized_v h,normalGram]
  have h₂ : coord 1 (E 2 x) = 0 := by simp [normalized_v h,normalGram]
  have h₃ : coord 1 (E 3 x) = 0 := by simp [normalized_v h,normalGram]
  have hl := hierarchy_lower h C n (coord 1) 0 (by linarith) (by linarith)
    (by rw [h₀,h₁,h₂,h₃]; norm_num)
  have hu := hierarchy_upper h C n (coord 1) 1 (by linarith) (by linarith)
    (by rw [h₀,h₁,h₂,h₃]; norm_num)
  exact ⟨by simpa using hl,by simpa using hu⟩

theorem sloped_mass (h : ClassicalAt M E n x)
    (hg : GeometrySmall (low n) M E x ε) (he : ε ≤ 1/16) (C : Cutoff)
    (ht : t ∈ Icc (-1:ℝ) (1/3)) :
    |sloped t (hierarchy n C M E x)| ≤ 2 * hierarchyMass n C M E x := by
  obtain ⟨hl,hu⟩ := time_mass h hg he C
  obtain ⟨hv,hw⟩ := v_mass h.toNormalizedAt n C
  have h₀ := mul_nonneg hv (show 0 ≤ 1+t by linarith [ht.1])
  have h₁ := mul_le_mul_of_nonneg_left ht.2 hv
  have hd : timeFlux n C M E x = hierarchy n C M E x 0 + hierarchy n C M E x 1 := rfl
  rw [sloped_apply,abs_le]
  constructor <;> linarith

theorem collar_mass (h : ClassicalAt M E n x)
    (hg : GeometrySmall (low n) M E x ε) (he : ε ≤ 1/16) (C : Cutoff)
    (ht : t ∈ Icc (-1:ℝ) (-(1/2))) :
    (1/4)*hierarchyMass n C M E x ≤ sloped t (hierarchy n C M E x) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := time_frame h hg he
  have ha : sloped t (E 0 x) = 1 := by simp [sloped_apply,h.incoming]
  have hb : 3/8 ≤ sloped t (E 1 x) := by
    change |E 1 x 0 + E 1 x 1 - 1| ≤ _ at h₁
    norm_num [sloped_apply,normalized_v h.toNormalizedAt,normalGram] at h₁ ⊢
    linarith [(abs_le.mp h₁).1,ht.2]
  have hd (i : Slot) (hi : Horizontal i) (hz : |time (E i x)| ≤ 1/8) :
      sloped t (E i x)^2 ≤ 1/64 := by
    have hv : E i x 1 = 0 := by
      rcases hi with rfl|rfl <;> simp [normalized_v h.toNormalizedAt,normalGram]
    change |E i x 0 + E i x 1| ≤ _ at hz
    rw [hv,add_zero] at hz
    rw [sloped_apply,hv,mul_zero,sub_zero]
    nlinarith [sq_abs (E i x 0),abs_nonneg (E i x 0)]
  apply hierarchy_lower h.toNormalizedAt C n (sloped t) (1/4) (by linarith) (by linarith)
  rw [ha]
  linarith [hd 2 (.inl rfl) h₂,hd 3 (.inr rfl) h₃]

theorem collar_comparison (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec} {ε t : ℝ},
      x ∈ K → ClassicalAt M E n x → 0 ≤ ε → ε ≤ 1/16 →
      geometrySum (low n) M E x ≤ ε^2 → t ∈ Icc (-1:ℝ) (-(1/2)) → ∀ C : Cutoff,
      C.μ * fieldSum n (W M E) x ≤ A * sloped t (hierarchy n C M E x) ∧
      sloped t (hierarchy n C M E x) ≤ A *
        (fieldSum n (W M E) x + sumSq n (correction M E) x) := by
  obtain ⟨B,hB,hb⟩ := mass_comparison n hc hk
  refine ⟨4*B,by linarith,?_⟩
  intro M E x ε t hx h hn he hg ht C
  obtain ⟨hl,hu⟩ := hb hx h C
  have hw := collar_mass h ⟨h.annulus,hn,hg⟩ he C ht
  have hs := (le_abs_self _).trans (sloped_mass h ⟨h.annulus,hn,hg⟩ he C
    ⟨ht.1,ht.2.trans (by norm_num)⟩)
  have hm := (v_mass h.toNormalizedAt n C).1.trans (v_mass h.toNormalizedAt n C).2
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left hw (zero_le_one.trans hB)]
  · linarith only [hu,hs,hm]

end Vacuum.Geometry.Spin.Spherical.Calc
