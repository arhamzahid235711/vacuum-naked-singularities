module

public import Vacuum.Global.TimelikeSteps

/-!
# Existence of a past-inextendible timelike chain

The successive segments need not have any uniform length over the whole
extension. Instead, their displacements are chosen locally bounded away
from zero. This rules out convergence to an interior point.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient

section Choice
variable {Y J : Type*} [MetricSpace Y] (N : Ambient Y J)

/-- A choice of segments whose displacements are locally bounded below.
No measurability or continuity of the choice is needed. -/
theorem select_steps : ∃ σ : Y → ℝ → Y,
    (∀ y, N.Straight (σ y) ∧ σ y 0 = y) ∧
    ∀ y : Y, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 y, δ < dist (σ z (-1)) z := by
  classical
  let R (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let possible (z : Y) (n : ℕ) :=
    ∃ σ : ℝ → Y, N.Straight σ ∧ σ 0 = z ∧ R n < dist (σ (-1)) z
  have hnear (y : Y) : ∃ n, ∀ᶠ z in 𝓝 y, possible z n := by
    obtain ⟨δ,hδ,hh⟩ := N.displacement_near y
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n, hh.mono ?_⟩
    rintro z ⟨σ,hs,hz,hd⟩
    exact ⟨σ,hs,hz,hn.trans hd⟩
  have hw (y : Y) : ∃ n, possible y n := by
    obtain ⟨n,hn⟩ := hnear y
    exact ⟨n,hn.self_of_nhds⟩
  choose σ hs hz hd using fun y => Nat.find_spec (hw y)
  refine ⟨σ, fun y => ⟨hs y,hz y⟩, ?_⟩
  intro y
  obtain ⟨n,hn⟩ := hnear y
  refine ⟨R n, by unfold R; positivity, hn.mono ?_⟩
  intro z hzn
  have hle := Nat.find_min' (hw z) hzn
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hle) _)) (hd z)

theorem corners (y : Y) :
    ∃ (p : ℕ → Y) (σ : ℕ → ℝ → Y), p 0 = y ∧
      (∀ n, N.Straight (σ n) ∧ σ n 0 = p n ∧ σ n (-1) = p (n+1)) ∧
      ¬ ∃ x, Tendsto p atTop (𝓝 x) := by
  obtain ⟨step,hs,hd⟩ := N.select_steps
  let p := Nat.rec (motive := fun _ => Y) y (fun _ z => step z (-1))
  refine ⟨p, fun n => step (p n), rfl, fun n => ⟨(hs _).1,(hs _).2,rfl⟩, ?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨δ,hδ,hgap⟩ := hd x
  have hlim : Tendsto (fun n => dist (p (n+1)) (p n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hx.comp (tendsto_add_atTop_nat 1)).dist hx
  obtain ⟨n,hn,hn'⟩ :=
    ((hx.eventually hgap).and (hlim.eventually (eventually_lt_nhds hδ))).exists
  exact hn.not_ge hn'.le

end Choice

variable {Y J : Type*} [TopologicalSpace Y] {N : Ambient Y J}

/-- Glue the chart segments including their common endpoints. -/
theorem glue {p : ℕ → Y} {σ : ℕ → ℝ → Y}
    (h : ∀ n, N.Straight (σ n) ∧ σ n 0 = p n ∧ σ n (-1) = p (n+1)) :
    ∃ γ, N.TimelikeChain γ ∧ ∀ n : ℕ, γ (-n) = p n := by
  let γ : ℝ → Y := fun t => σ ⌊-t⌋₊ (t + ⌊-t⌋₊)
  have hg (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(n:ℝ)-1) (-n)) :
      γ t = σ n (t+n) := by
    rcases ht.1.eq_or_lt with he | hl
    · have he' : t = -((n+1 : ℕ) : ℝ) := by push_cast; linarith
      have ht' : t+n = -1 := by linarith
      rw [ht', (h n).2.2]
      unfold γ
      rw [he', neg_neg, Nat.floor_natCast, neg_add_cancel]
      exact (h _).2.1
    · have ht₀ : 0 ≤ -t := by linarith only [ht.2, Nat.cast_nonneg (α := ℝ) n]
      have he : ⌊-t⌋₊ = n := (Nat.floor_eq_iff ht₀).mpr
        ⟨by linarith only [ht.2], by linarith only [hl]⟩
      simp only [γ, he]
  have hc (n : ℕ) : ContinuousOn γ (Icc (-(n:ℝ)-1) (-n)) := by
    apply ((h n).1.cont.comp (f := fun t : ℝ => t+n)
      (continuous_id.add continuous_const).continuousOn ?_).congr (fun t ht => hg n t ht)
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hfin (n : ℕ) : ContinuousOn γ (Icc (-(n:ℝ)) 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hboth := (hc n).union_of_isClosed ih isClosed_Icc isClosed_Icc
      rw [Icc_union_Icc_eq_Icc (by linarith) (by simp)] at hboth
      simpa [neg_add, sub_eq_add_neg, add_comm] using hboth
  refine ⟨γ, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨n,hn⟩ := exists_nat_gt (-t)
    have hlow : -(n:ℝ) < t := by linarith
    apply ((hfin n) t ⟨hlow.le,ht⟩).mono_of_mem_nhdsWithin
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_gt_nhds hlow).filter_mono nhdsWithin_le_nhds] with s hs hs'
    exact ⟨hs'.le,hs⟩
  · intro n
    refine ⟨σ n, (h n).1, fun t ht => ?_⟩
    rw [hg n (t-n) ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_add_cancel]
  intro n
  simp only [γ, neg_neg, Nat.floor_natCast, neg_add_cancel, (h n).2.1]

/-- Through any ambient event there is a continuous, piecewise timelike
curve with no past endpoint in the interior. The metric used to select
the segments does not appear in the statement. -/
theorem past_chain [TopologicalSpace.MetrizableSpace Y] (N : Ambient Y J) (y : Y) :
    ∃ γ, N.TimelikeChain γ ∧ γ 0 = y ∧ ¬ ∃ x, Tendsto γ atBot (𝓝 x) := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨p,σ,h₀,hs,hno⟩ := N.corners y
  obtain ⟨γ,hc,hp⟩ := glue hs
  refine ⟨γ,hc,by simpa using (hp 0).trans h₀, ?_⟩
  rintro ⟨x,hx⟩
  have hneg : Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  exact hno ⟨x,(hx.comp hneg).congr' (Eventually.of_forall hp)⟩

end Vacuum.Global.Ambient
