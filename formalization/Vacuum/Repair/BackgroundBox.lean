module

public import Vacuum.Repair.BackgroundLaw

/-!
# Exact lower terms and prescribed open inequalities on the physical cylinder
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Vacuum.Cylinder

def zone (q : Event) (ℓ T : ℝ) := {z : Event | |z.1-q.1| < T*ℓ ∧ ‖z.2-q.2‖ ≤ 2*ℓ}

def read {ι : Type} (W : ℝ → Wave.Field ι) (z : Event) := atPoint (W z.1) z.2

def column {ι : Type} (W : ℝ → Wave.Field ι) : Column ι := fun i z => W z.1 i z.2

namespace Quasi

variable {ι : Type} [Fintype ι] {Q : Quasi ι} {m : ℕ} {q : Event} {U : Wave.Field ι}
  {W : ℝ → Wave.Field ι} {ℓ T M : ℝ} {z : Event}

structure Box (Q : Quasi ι) (m : ℕ) (q : Event) (ℓ T M : ℝ)
    (U : Wave.Field ι) (W : ℝ → Wave.Field ι) : Prop where
  base : Q.linear.Box m q ℓ T M U W
  equation : ∀ z ∈ zone q ℓ T, ∀ i, td (column W i) z = Q.rhs z (W z.1) i z.2

lemma values {S : System ι} (h : S.Box m q ℓ T M U W) (hm : 2 ≤ m)
    (hl : 0 < ℓ) (ht : |z.1-q.1| < T*ℓ) : ‖read W z‖ ≤ embedding 4 * M := by
  have he := h.energy _ (System.time_mem hl ht).le
  have hw : read W z =
      atPoint (System.rescale q ℓ W (System.unitTime q ℓ z.1)) (System.unitSpace q ℓ z.2) := by
    funext i
    simp [read,atPoint,System.rescale,System.unitTime,System.unitSpace,
      mul_div_cancel₀ _ hl.ne',smul_inv_smul₀ hl.ne']
  rw [hw]
  exact (he.1.values (by norm_num) hm _).trans
    (mul_le_mul_of_nonneg_left he.2 (embedding_nonneg _))

lemma shrink {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (C T : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ b ∧ T*d < δ ∧ 2*d < δ ∧ embedding 4 * (C*d^2) < δ := by
  have he : ∀ᶠ d : ℝ in 𝓝 0,
      d ≤ b ∧ T*d < δ ∧ 2*d < δ ∧ embedding 4 * (C*d^2) < δ := by
    have hh (f : ℝ → ℝ) (hs : Continuous f) (h : f 0 = 0) :
        ∀ᶠ d : ℝ in 𝓝 0, f d < δ :=
      (hs.tendsto 0).eventually (gt_mem_nhds (by rw [h]; exact hδ))
    exact (show ∀ᶠ d : ℝ in 𝓝 0, d ≤ b from Iic_mem_nhds hb).and
      ((hh _ (by fun_prop) (by simp)).and ((hh _ (by fun_prop) (by simp)).and
      (hh _ (by fun_prop) (by simp))))
  exact ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

theorem launch (Q : Quasi ι) {K : Set Event} (hK : IsCompact K)
    (h : ∀ p ∈ K, Q.regular p) {P : Event × State ι → Prop}
    (hp : ∀ p ∈ K, ∀ᶠ w in 𝓝 (p,(0 : State ι)), P w) (hm : 7 ≤ m) (hT : 0 < T) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ q ∈ K, ∀ ℓ, 0 < ℓ → ℓ ≤ b →
    ∀ ε > (0:ℝ), ε ≤ b^2 → ∀ U, Slice 4 U → size m U ≤ ε →
    ∃ W, Q.Box m q ℓ T (C*ε) U W ∧ ∀ z ∈ zone q ℓ T, P (z,read W z) := by
  obtain ⟨b,hb,C,hC,go⟩ := Q.linear.chart_launch hK (fun p hp => (h p hp).linear) hm hT
  obtain ⟨δ,hδ,hs⟩ := tube hK (P := fun w => P w ∧ Q.exactAt w)
    fun p hq => (hp p hq).and (h p hq).linearization.2
  obtain ⟨d,hd,hdb,hdt,hdx,hdu⟩ := shrink hb hδ C T
  refine ⟨d,hd,C,hC,fun q hq ℓ hl hl' ε he he' U hu hU => ?_⟩
  obtain ⟨W,hW⟩ := go q hq ℓ hl (hl'.trans hdb) ε he
    (he'.trans (pow_le_pow_left₀ hd.le hdb 2)) U hu hU
  have hgood (z : Event) (hz : z ∈ zone q ℓ T) :
      P (z,read W z) ∧ Q.exactAt (z,read W z) := by
    apply hs q hq
    · rw [Prod.dist_eq,Real.dist_eq,dist_eq_norm,max_lt_iff]
      exact ⟨hz.1.trans_le (mul_le_mul_of_nonneg_left hl' hT.le) |>.trans hdt,
        hz.2.trans_lt ((mul_le_mul_of_nonneg_left hl' (by norm_num)).trans_lt hdx)⟩
    exact (values hW (by omega) hl hz.1).trans_lt
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hC.le)
        (embedding_nonneg _)).trans_lt hdu)
  refine ⟨W,⟨hW,fun z hz i => ?_⟩,fun z hz => (hgood z hz).1⟩
  have heq := (hW.equation _ hz.1 i _ hz.2).deriv
  exact heq.trans (congrArg (fun r => (∑ j, ∑ k, Q.A k i j (z,read W z) *
    diff k (W z.1 j) z.2) + r) ((hgood z hz).2 i))

end Quasi
end LocalWave
end Vacuum.Repair
