module

public import Vacuum.Cap.NegativeContact
public import Vacuum.Cap.FrontPass

/-!
# Annular comparison for actual extracted vacuum limits

The hypotheses above the two positive solutions are the high estimates,
the changes of chart and scale, and identification in the regular
negative region. The normalization, positive-side smallness, continuity
of the common trace and absolute mixed majorants needed in the comparison
are obtained after taking the limit.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

variable {M N M' N' : ℕ → Lorentz} {E F E' F' : ℕ → Tetrad}
    {k l n m : ℕ} {a b a' b' d d' : ℝ}
    {L R L' R' : Lorentz} {σ τ : ℕ → ℕ}

theorem Selected.common (s : Triple M M' E E' a b d n k)
    (t : Triple N N' F F' a' b' d' m l)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hb : 1/5 < b) (hb' : 1/5 < b')
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (p : Selected M E a b k σ L) (q : Selected N F a' b' l τ R)
    (he : Behind L R (frameLimit (E ∘ σ)) (frameLimit (F ∘ τ))) :
    Face.Common ⟨L,R,frameLimit (E ∘ σ),frameLimit (F ∘ τ)⟩ := by
  have hf := facing s.core.left hb.le hσ p.crossing
  have hg := facing t.core.left hb'.le hτ q.crossing
  have hp := (p.extension s hk hb hσ).scope
  have hq := (q.extension t hl hb' hτ).scope
  have ha := reaches_negative (a:=a) (b:=b) (by linarith [s.core.left.lower]) (by linarith)
  have ha' := reaches_negative (a:=a') (b:=b') (by linarith [t.core.left.lower]) (by linarith)
  exact Matched.common hf hg hp hq (he.matched hp hq ha ha' hf hg)

theorem actual_slab :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ {M N M' N' : ℕ → Lorentz} {E F E' F' : ℕ → Tetrad}
      {k l n m : ℕ} {a b a' b' d d' ε : ℝ}
      {L R L' R' : Lorentz} {σ τ : ℕ → ℕ},
    Triple M M' E E' a b d n k → Triple N N' F F' a' b' d' m l →
    2 ≤ k → 2 ≤ l → 1/5 < b → 1/5 < b' → StrictMono σ → StrictMono τ →
    Selected M E a b k σ L → Selected M' E' a b k σ L' →
    Selected N F a' b' l τ R → Selected N' F' a' b' l τ R' →
    Behind L R (frameLimit (E ∘ σ)) (frameLimit (F ∘ τ)) →
    Behind L' R' (frameLimit (E' ∘ σ)) (frameLimit (F' ∘ τ)) →
    K*d^2 ≤ ε^2 → K*d'^2 ≤ ε^2 → 0 ≤ ε → ε ≤ 1/32768 →
    Slab ⟨L,R,frameLimit (E ∘ σ),frameLimit (F ∘ τ)⟩
      ⟨L',R',frameLimit (E' ∘ σ),frameLimit (F' ∘ τ)⟩ 1 ε := by
  obtain ⟨K,hK,h⟩ := budget_tail
  refine ⟨K,hK,?_⟩
  intro M N M' N' E F E' F' k l n m a b a' b' d d' ε L R L' R' σ τ
    s t hk hl hb hb' hσ hτ p p' q q' he he' hd hd' hε hε'
  have heps : ε^2 ≤ 1 := pow_le_one₀ hε (hε'.trans (by norm_num))
  exact positive_slab (p.extension s hk hb hσ) (q.extension t hl hb' hτ)
    (p'.extension s.other hk hb hσ) (q'.extension t.other hl hb' hτ)
    (s.transition_after hb hσ) (t.transition_after hb' hτ)
    (hσ.tendsto_atTop.eventually (h s.core.left hb.le hd heps))
    (hτ.tendsto_atTop.eventually (h t.core.left hb'.le hd' heps))
    (hσ.tendsto_atTop.eventually (h s.core.right hb.le hd heps))
    (hτ.tendsto_atTop.eventually (h t.core.right hb'.le hd' heps))
    hε hε' (Selected.common s t hk hl hb hb' hσ hτ p q he)
      (Selected.common s.other t.other hk hl hb hb' hσ hτ p' q' he')

end Vacuum.Cap
