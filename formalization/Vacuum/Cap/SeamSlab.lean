module

public import Vacuum.Cap.ClosedSelection

/-!
# Annular comparison with the signed bounds ending exactly at s=1/5

The unweighted extension at the seam comes only from the regular
collar, so its local size has no role in the inequality threshold.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

variable {M N M' N' : ℕ → Lorentz} {E F E' F' : ℕ → Tetrad}
    {k l n m : ℕ} {a a' d d' : ℝ}
    {U V : Set Vec} {L R L' R' : Lorentz} {σ τ : ℕ → ℕ}

theorem Taken.common (s : Triple M M' E E' a (1/5) d n k)
    (t : Triple N N' F F' a' (1/5) d' m l)
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (r : PolarCollar M M' E E' k U) (r' : PolarCollar N N' F F' l V)
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (p : Taken M E a k U σ L) (q : Taken N F a' l V τ R)
    (he : Behind L R (frameLimit (E ∘ σ)) (frameLimit (F ∘ τ))) :
    Face.Common ⟨L,R,frameLimit (E ∘ σ),frameLimit (F ∘ τ)⟩ := by
  have hf := facing s.core.left le_rfl hσ p.crossing
  have hg := facing t.core.left le_rfl hτ q.crossing
  have hp := (p.extension s r hk hσ).scope
  have hq := (q.extension t r' hl hτ).scope
  exact Matched.common hf hg hp hq (he.matched hp hq s.neg_reach t.neg_reach hf hg)

theorem seam_slab :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ {M N M' N' : ℕ → Lorentz} {E F E' F' : ℕ → Tetrad}
      {k l n m : ℕ} {a a' d d' ε : ℝ}
      {U V : Set Vec} {L R L' R' : Lorentz} {σ τ : ℕ → ℕ},
    Triple M M' E E' a (1/5) d n k → Triple N N' F F' a' (1/5) d' m l →
    2 ≤ k → 2 ≤ l → PolarCollar M M' E E' k U → PolarCollar N N' F F' l V →
    StrictMono σ → StrictMono τ →
    Taken M E a k U σ L → Taken M' E' a k U σ L' →
    Taken N F a' l V τ R → Taken N' F' a' l V τ R' →
    Behind L R (frameLimit (E ∘ σ)) (frameLimit (F ∘ τ)) →
    Behind L' R' (frameLimit (E' ∘ σ)) (frameLimit (F' ∘ τ)) →
    K*d^2 ≤ ε^2 → K*d'^2 ≤ ε^2 → 0 ≤ ε → ε ≤ 1/32768 →
    Slab ⟨L,R,frameLimit (E ∘ σ),frameLimit (F ∘ τ)⟩
      ⟨L',R',frameLimit (E' ∘ σ),frameLimit (F' ∘ τ)⟩ 1 ε := by
  obtain ⟨K,hK,h⟩ := budget_tail
  refine ⟨K,hK,?_⟩
  intro M N M' N' E F E' F' k l n m a a' d d' ε U V L R L' R' σ τ
    s t hk hl r r' hσ hτ p p' q q' he he' hd hd' hε hε'
  have heps : ε^2 ≤ 1 := pow_le_one₀ hε (hε'.trans (by norm_num))
  exact positive_slab (p.extension s r hk hσ) (q.extension t r' hl hτ)
    (p'.extension s.other r.other hk hσ) (q'.extension t.other r'.other hl hτ)
    (r.transition_after s hσ) (r'.transition_after t hτ)
    (hσ.tendsto_atTop.eventually (h s.core.left le_rfl hd heps))
    (hτ.tendsto_atTop.eventually (h t.core.left le_rfl hd' heps))
    (hσ.tendsto_atTop.eventually (h s.core.right le_rfl hd heps))
    (hτ.tendsto_atTop.eventually (h t.core.right le_rfl hd' heps))
    hε hε' (Taken.common s t hk hl r r' hσ hτ p q he)
      (Taken.common s.other t.other hk hl r.other r'.other hσ hτ p' q' he')

end Vacuum.Cap
