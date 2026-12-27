module

public import Vacuum.Repair.UniformSample

/-!
# Cauchy samples in physical units and analytic changes to and from moving gradients
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Hyper

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ} {Q : Equation ι}

theorem near_cost {f : κ → Base ι → ℝ} {K : Set Event} (hK : IsCompact K)
    (h : ∀ p ∈ K, applicable f p) (hm : 7 ≤ m) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ q ∈ K, ∀ p ∈ ball q b, costAt f m p b C := by
  apply uniform_compact hK (P:=fun q b C => ∀ p ∈ ball q b, costAt f m p b C)
  · intro p hp
    obtain ⟨b,hb,C,hc,go⟩ := (h p hp).local_cost hm
    refine ⟨b/2,half_pos hb,C,hc,fun q hq y hy =>
      (go y ?_).mono (half_le_self hb.le) le_rfl⟩
    rw [mem_ball] at *
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  intro p b C b' C' hs _ hb hc q hq
  exact (hs q (ball_subset_ball hb hq)).mono hb hc

def initialJet (D E : Wave.Field ι) : Wave.Field (Slot ι)
  | (i,none) => D i
  | (i,some none) => E i
  | (i,some (some k)) => diff k (D i)

def trueJet (U : Column ι) : Column (Slot ι)
  | (i,none) => U i
  | (i,some none) => td (U i)
  | (i,some (some k)) => sd k (U i)

def window (m : ℕ) (p : Space) (ℓ M : ℝ) (U : Wave.Field ι) : Prop :=
  ∃ D : Wave.Field ι, Slice 4 D ∧ size m D ≤ M ∧
    ∀ x, ‖x‖ < 2 → ∀ i, D i x = U i (p+ℓ • x)

def sliceAt (U : Column ι) (t : ℝ) : Wave.Field ι := fun i => atTime (U i) t

def controlled (m : ℕ) (q : Event) (ℓ T M : ℝ) (U : Column ι) : Prop :=
  ∀ t, |t-q.1| < T*ℓ → window m q.2 ℓ M (sliceAt (trueJet U) t)

def agrees (q : Event) (ℓ : ℝ) (D E : Wave.Field ι) (U : Column ι) : Prop :=
  ∀ x, ‖x-q.2‖ < 2*ℓ → ∀ i, U i (q.1,x) = D i x ∧ td (U i) (q.1,x) = E i x

namespace Equation

def setup (Q : Equation ι) (i : Slot ι) (w : Level ι) :=
  match i.2 with
  | none => head qSlot w.2 i.1
  | some none => head tSlot w.2 i.1
  | some (some d) => ∑ k, Q.L d k (base w) * head (dSlot k) w.2 i.1

def project (Q : Equation ι) (i : Slot ι) (w : Level ι) :=
  match i.2 with
  | none => head qSlot w.2 i.1
  | some a => Q.slope w a i.1

theorem Background.setup {p : Event} (h : Q.Background p) : applicable Q.setup p := by
  constructor
  · filter_upwards [h.valid] with w hw
    rintro ⟨i,_|(_|d)⟩
    · exact contDiffAt_pi.mp (smooth_head qSlot).contDiffAt i
    · exact contDiffAt_pi.mp (smooth_head tSlot).contDiffAt i
    exact ContDiffAt.sum (s:=Finset.univ) fun k _ =>
      (hw.1.left d k).mul (contDiffAt_pi.mp (smooth_head (dSlot k)).contDiffAt i)
  refine Eventually.of_forall fun _ => ?_
  rintro ⟨i,_|(_|d)⟩ <;> simp [Equation.setup,head]

theorem Background.project {p : Event} (h : Q.Background p) : applicable Q.project p := by
  constructor
  · filter_upwards [h.valid] with w hw
    rintro ⟨i,_|a⟩
    · exact contDiffAt_pi.mp (smooth_head qSlot).contDiffAt i
    exact contDiffAt_pi.mp (hw.1.slope_reg a) i
  refine Eventually.of_forall fun _ => ?_
  rintro ⟨i,_|a⟩ <;> simp [Equation.project,head,slope_zero]

lemma Consistent.project {D : Set Event} {Y : Column (Slot ι)} (h : Q.Consistent D Y)
    {z : Event} (hz : z ∈ D) (i : Slot ι) :
    Q.project i (record Y z) = trueJet (unknown Y) i z := by
  rcases i with ⟨i,_|(_|k)⟩
  · rfl
  · exact (h.time hz i).symm
  exact h.aligned _ hz k i

end Equation
end LocalWave
end Vacuum.Repair
