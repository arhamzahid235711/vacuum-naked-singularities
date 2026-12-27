module

public import Vacuum.Repair.EnergyWindow

/-!
# Uniform smooth wave launch and restart with no loss from the first-order energy
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Vacuum.Cylinder.System Hyper

variable {ι : Type} [Fintype ι] {m : ℕ} {q : Event} {ℓ T M b C t : ℝ}
    {W : ℝ → Wave.Field ι}

lemma pull_window (hℓ : 0 < ℓ) (ht : |t-q.1| < T*ℓ)
    (he : ∀ s, |s| ≤ T → Slice 4 (Vacuum.Cylinder.System.rescale q ℓ W s) ∧ size m (Vacuum.Cylinder.System.rescale q ℓ W s) ≤ M) :
    window m q.2 ℓ M (W t) := by
  obtain ⟨hs,hb⟩ := he _ (time_mem hℓ ht).le
  refine ⟨_,hs,hb,fun x _ i => ?_⟩
  simp only [Vacuum.Cylinder.System.rescale,unitTime,mul_div_cancel₀ _ hℓ.ne',add_sub_cancel]

lemma pick (E : ℝ → Prop) (h : ∀ᶠ d in 𝓝 0, E d) : ∃ d : ℝ, 0 < d ∧ E d :=
  ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

lemma tiny (c : ℝ) (hb : 0 < b) : ∀ᶠ d : ℝ in 𝓝 0, c*d < b :=
  ((continuous_const.mul continuous_id).tendsto 0).eventually (gt_mem_nhds (by simpa using hb))

namespace Equation
variable {Q : Equation ι} {P : Event × Inputs ι → Prop} {K : Set Event}

theorem controlled_of_rescale {Y : ℝ → Wave.Field (Slot ι)} (hℓ : 0 < ℓ)
    (h : Q.Consistent (interiorBox q ℓ T) (column Y))
    (hc : ∀ p ∈ ball q b, costAt Q.project m p b C)
    (hl : ℓ ≤ b) (hT : T*ℓ ≤ b) (hm : M ≤ b) (hp : 0 ≤ C)
    (he : ∀ s, |s| ≤ T → Slice 4 (Vacuum.Cylinder.System.rescale q ℓ Y s) ∧ size m (Vacuum.Cylinder.System.rescale q ℓ Y s) ≤ M) :
    controlled m q ℓ T (C*M) (unknown (column Y)) := by
  intro t ht
  have hd : (t,q.2) ∈ ball q b := by
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,dist_self,max_lt_iff]
    exact ⟨ht.trans_le hT,hℓ.trans_le hl⟩
  refine mapped_window (q:=(t,q.2)) (hc (t,q.2) hd) (pull_window (q:=q) hℓ ht he) hm hℓ hl hp (fun x hx i => ?_)
  exact (h.project (z:=(t,x)) ⟨ht,hx⟩ i).symm

def admitted (Q : Equation ι) (P : Event × Inputs ι → Prop) (w : Level ι) : Prop :=
  Q.suitable w ∧ P (Q.jetAt w)

lemma Background.admitted {p : Event} (h : Q.Background p)
    (hp : ∀ᶠ ξ in 𝓝 (p,(0 : Inputs ι)), P ξ) :
    ∀ᶠ u in 𝓝 (p,(0 : State (Slot ι))), Q.admitted P u := by
  have ht := h.valid.self_of_nhds.1.jet_reg.continuousAt.tendsto
  rw [jet_zero] at ht
  exact h.valid.and (ht.eventually hp)

theorem launch (hK : IsCompact K) (h : ∀ p ∈ K, Q.Background p)
    (hp : ∀ p ∈ K, ∀ᶠ ξ in 𝓝 (p,(0 : Inputs ι)), P ξ) (hm : 7 ≤ m) (ht : 0 < T) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ q ∈ K, ∀ ℓ, 0 < ℓ → ℓ ≤ b →
      ∀ ε > (0:ℝ), ε ≤ b → ∀ D E : Wave.Field ι, window m q.2 ℓ ε (initialJet D E) →
      ∃ U, Q.Solution (interiorBox q ℓ T) U ∧ agrees q ℓ D E U ∧ controlled m q ℓ T (C*ε) U ∧
        ∀ z ∈ interiorBox q ℓ T, P (z,arguments U z) := by
  obtain ⟨a,ha,A,hA,go⟩ := Q.system.launch hK (fun p hq => (h p hq).lawful)
    (P:=Q.admitted P) (fun p hq => (h p hq).admitted (hp p hq)) hm ht
  obtain ⟨b,hb,B,hB,init⟩ := uniform_cost hK (fun p hp => (h p hp).setup) hm
  obtain ⟨c,hc,C,hC,read⟩ := near_cost hK (fun p hp => (h p hp).project) hm
  obtain ⟨d,hd,ha',hb',hc',ht',hi',hk'⟩ := pick _
    ((gt_mem_nhds ha : ∀ᶠ d in 𝓝 0, d < a).and <|
      (gt_mem_nhds hb : ∀ᶠ d in 𝓝 0, d < b).and <|
      (gt_mem_nhds hc : ∀ᶠ d in 𝓝 0, d < c).and <|
      (tiny T hc).and <| (tiny B (pow_pos ha 2)).and (tiny (A*B) hc))
  refine ⟨d,hd,C*(A*B),by positivity,fun q hq ℓ hl hl' ε he he' D E hw => ?_⟩
  obtain ⟨V,hv,hv',hV⟩ := setup_window (init q hq) hw
    (he'.trans hb'.le) hl (hl'.trans hb'.le) hB.le
  obtain ⟨W,hW,hs⟩ := go q hq ℓ hl (hl'.trans ha'.le) (B*ε) (mul_pos hB he)
    ((mul_le_mul_of_nonneg_left he' hB.le).trans hi'.le) V hv hv'
  have hp := patch (Q:=Q) hW (fun z hz => (hs z hz).1)
  have h₀ := hV W hW.base.init
  have hr := h₀.consistent ht hl hp
  refine ⟨_,hr.solution,h₀.agreement ht hl hp,?_,fun z hz => ?_⟩
  · rw [mul_assoc,mul_assoc]
    refine controlled_of_rescale hl hr (read q hq) (hl'.trans hc'.le)
      ((mul_le_mul_of_nonneg_left hl' ht.le).trans ht'.le) ?_ hC.le hW.base.energy
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left he' (mul_pos hA hB).le).trans hk'.le
  rw [← hr.jet_read hz]
  exact (hs z (interior_mem hz)).2

end Equation
end LocalWave
end Vacuum.Repair
