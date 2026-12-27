module

public import Vacuum.Repair.OverlapBudget

/-!
# Recovering full data windows from arbitrary local representatives on unit subballs
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Einstein

variable {ι : Type} [Fintype ι] {m : ℕ} {U V : Wave.Field ι} {M C : ℝ}
    {a p : Space} {ℓ : ℝ}

omit [Fintype ι] in
lemma paste_slice (ha : ‖a‖ ≤ 2) (h : Slice 4 U) (g : Slice 4 V) :
    Slice 4 (paste a U V) := by
  refine ⟨fun i => (g.smooth i).add ((spot_smooth _).mul
    ((move_smooth (h.smooth i) _).sub (g.smooth i))),fun i x hx => ?_⟩
  have he : 1 ≤ ‖x-a‖ := by linarith [norm_sub_norm_le x a]
  simp [paste,g.outside _ x hx,spot_outside he]

lemma paste_bound (hu : Slice 4 U) (he : size m U ≤ M) (hv : Slice 4 V)
    (h : Budget m (C*M) V) (a : Space) :
    Budget m ((C+cutPrice m (1/2)*(1+C))*M) (paste a U V) := by
  intro i w hw
  have hh := (move_smooth (hu.smooth i) (-a)).sub (hv.smooth i)
  have ha : ∀ v : Word, v.length ≤ w.length →
      L2Bound (M+C*M) (jet v (Wave.move (-a) (U i)-V i)) := by
    intro v ht
    rw [jet_sub_smooth (move_smooth (hu.smooth i) _) (hv.smooth i),move_jet (hu.smooth i)]
    exact ((budget_of_slice hu he i v (ht.trans hw)).move _).sub (h i v (ht.trans hw))
  have hp := l2_product w (spot_smooth a) hh
    (fun v ht => spot_bound a v (ht.trans hw)) ha
  rw [paste,jet_add_smooth (g:=spot a * (Wave.move (-a) (U i) - V i)) (hv.smooth i) ((spot_smooth a).mul hh)]
  apply ((h i w hw).add hp).mono
  rw [add_mul,mul_assoc (cutPrice ..),add_mul,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hw) (jetPeak_pos ..).le) (ha _ le_rfl).nonneg)

def halfWindow (m : ℕ) (p : Space) (ℓ M : ℝ) (U : Wave.Field ι) : Prop :=
  ∃ V, Slice 4 V ∧ size m V ≤ M ∧
    ∀ x, ‖x‖ < 1 → ∀ i, V i x = U i (p+ℓ • x)

def covers (p : Space) (ℓ : ℝ) (U V : Wave.Field ι) (S : Finset Space) : Prop :=
  ∀ x, (∃ a ∈ S, ‖x-a‖ < 1/2) → ∀ i, V i x = U i (p+ℓ • x)

lemma assemble (ι : Type) [Fintype ι] (m : ℕ) (S : Finset Space) (hs : ∀ a ∈ S, ‖a‖ ≤ 2) :
    ∃ C ≥ (0:ℝ), ∀ p ℓ M, ∀ U : Wave.Field ι,
      (∀ a ∈ S, halfWindow m (p+ℓ • a) ℓ M U) →
      ∃ V, Slice 4 V ∧ Budget m (C*M) V ∧ covers p ℓ U V S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,fun p ℓ M U _ => ⟨0,⟨fun _ => contDiff_const,fun _ _ _ => rfl⟩,?_,?_⟩⟩
    · rw [zero_mul]
      exact budget_zero m
    simp [covers]
  | @insert a S ha ih =>
    obtain ⟨C,hC,go⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
    have hc := cutPrice_pos m (1/2)
    refine ⟨C+cutPrice m (1/2)*(1+C),by positivity,fun p ℓ M U h => ?_⟩
    obtain ⟨V,hv,he,g⟩ := go p ℓ M U (fun b hb => h b (Finset.mem_insert_of_mem hb))
    obtain ⟨W,hw,hf,k⟩ := h a (Finset.mem_insert_self ..)
    refine ⟨_,paste_slice (hs _ (Finset.mem_insert_self ..)) hw hv,paste_bound hw hf hv he a,?_⟩
    intro x hx i
    have hh (ht : ‖x-a‖ < 1) : Wave.move (-a) (W i) x = U i (p+ℓ • x) := by
      change W i (x-a) = _
      rw [k _ ht i,smul_sub,add_assoc,add_sub_cancel]
    rcases lt_or_ge ‖x-a‖ (1/2) with ht|ht
    · simp [paste,spot_inside ht,hh (by linarith)]
    have h₀ : V i x = U i (p+ℓ • x) := by
      obtain ⟨b,hb,hb'⟩ := hx
      apply g x _ i
      rcases Finset.mem_insert.mp hb with rfl|hb
      · linarith
      exact ⟨b,hb,hb'⟩
    rcases lt_or_ge ‖x-a‖ 1 with hk|hk
    · simp [paste,hh hk,h₀]
    simp [paste,spot_outside hk,h₀]

theorem glue_window (ι : Type) [Fintype ι] (m : ℕ) :
    ∃ C > (0:ℝ), ∀ p ℓ M, 0 ≤ M → ∀ U : Wave.Field ι,
      (∀ x, halfWindow m x ℓ M U) → window m p ℓ (C*M) U := by
  obtain ⟨S,hs,hc⟩ := (isCompact_closedBall (0:Space) 2).elim_nhds_subcover
    (fun a => ball a (1/2)) (fun _ _ => ball_mem_nhds _ (by norm_num))
  obtain ⟨A,hA,go⟩ := assemble ι m S (fun a ha => by simpa using hs a ha)
  obtain ⟨K,hK,hk⟩ := budget_cost ι m
  refine ⟨K*A+1,by positivity,fun p ℓ M hM U h => ?_⟩
  obtain ⟨V,hv,he,hw⟩ := go p ℓ M U (fun _ _ => h _)
  refine ⟨V,hv,(hk _ (mul_nonneg hA hM) _ he).trans ?_,fun x hx => hw x ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hc (show x ∈ closedBall (0 : Space) 2 by simpa using hx.le))
  exact ⟨a,ha,by simpa only [mem_ball,dist_eq_norm] using hx⟩

end LocalWave
end Vacuum.Repair
