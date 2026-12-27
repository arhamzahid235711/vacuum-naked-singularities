module

public import Vacuum.Geometry.RayBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Volume bounds for the weighted normal derivatives in the signed
primitives. The quadratic product contributes only B⁴. The weight
on the linear transverse term is paid from the mixed boost bound.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set MeasureTheory

variable {n : ℕ} {p q : ℝ} {K : Set Vec} {i j : Entry}

theorem RayBound.volume (h : RayBound p q (fun s : Site n => normal (s.connection i))
    (fun s => s.connection j)) (hc : IsCompact K) (hk : K ⊆ patch) (hp : -1 < p)
    (hq : -1 < q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {S : Set Vec} {e B : ℝ}, S ⊆ K →
      RayBudget n M E S e B →
      (∫ x in S, weightedSum n p (normal (connectionField M E i)) x) ≤
        A * (e^2 + (∫ x in S, weightedSum n q (connectionField M E j) x) +
          2*kernelMass * B^4) := by
  obtain ⟨A,ha,he⟩ := h.estimate hc hk
  refine ⟨A,ha,?_⟩
  intro M E S e B hs hb
  obtain ⟨G,hg,hm⟩ := hb.geom
  obtain ⟨ht,hu⟩ := hg.kernel S
  have hl : IntegrableOn (weightedSum n q (connectionField M E j)) S :=
    (compact_mag hb.compact (hb.domain j).patch_mem hq).mul_continuousOn
      (hb.domain j).sum_cont hb.compact
  have hd := ht.const_mul (2*B^2)
  apply le_trans (integral_mono_ae ((hb.domain i).source_integrable hp)
    (((hb.curvature.add hl).add hd).const_mul A) ?_)
  · rw [integral_const_mul,integral_add' (hb.curvature.add hl) hd,integral_add' hb.curvature hl,
      integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ ha
    apply add_le_add (add_le_add hb.curvature_le le_rfl)
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*B^2)).trans_eq (by ring)
  filter_upwards [hb.regular,hm] with x hx hh
  let s : Site n := ⟨M,E,x,hx.2.1,hx.2.2.trans hb.small⟩
  apply (he s (hs hx.1)).trans
  apply mul_le_mul_of_nonneg_left _ ha
  apply add_le_add le_rfl
  have hm' := mul_le_mul hh hx.2.2 (geometrySum_nonneg ..) (hg.nonneg _)
  have hl' := mul_le_mul hx.2.1.annulus.kernel_le hm'
    (mul_nonneg (geometrySum_nonneg ..) (geometrySum_nonneg ..))
    (mul_nonneg (by norm_num) (kernel_nonneg _))
  exact hl'.trans_eq (by ring)

theorem incoming_source_volume (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {S : Set Vec} {e B : ℝ}, S ⊆ K →
      RayBudget n M E S e B →
      (∫ x in S, weightedSum n (4/3) (normal (Bm M E)) x) ≤
        A * (e^2 + (∫ x in S, sumSq n (Bm M E) x) + 2*kernelMass * B^4) := by
  obtain ⟨A,ha,he⟩ := RayBound.volume (i:=.Bm) (j:=.Bm) (incoming_bound n)
    hc hk (by norm_num) (by norm_num)
  refine ⟨A,ha,?_⟩
  intro M E S e B hs hb
  simpa only [weightedSum,mag_zero,one_mul,show connectionField M E .Bm = Bm M E from rfl] using he hs hb

theorem transverse_source_volume (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {S : Set Vec} {e B d : ℝ}, S ⊆ K →
      RayBudget n M E S e B → Attains S (sumSq n (connectionField M E .BL)) (d^2) →
      (∫ x in S, weightedSum n (-(1/2)) (normal (connectionField M E .CL)) x) ≤
        A * (e^2 + 2 * (d^2 * kernelMass) + 2*kernelMass * B^4) := by
  obtain ⟨A,ha,he⟩ := RayBound.volume (transverse_bound n) hc hk (by norm_num) (by norm_num)
  refine ⟨A,ha,?_⟩
  intro M E S e B d hs hb hd
  exact (he hs hb).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (hb.weighted_entry .BL (by norm_num) hd)) le_rfl) ha)

end Vacuum.Geometry.Spin.Spherical.Calc
