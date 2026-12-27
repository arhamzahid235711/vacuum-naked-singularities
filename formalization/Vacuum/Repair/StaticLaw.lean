module

public import Vacuum.Repair.WaveUniqueness

/-!
# Exact spatial estimates for arbitrary smooth state maps via the stationary system
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r R T : ℝ}
    {p : Space} {z : Event} {U : Field ι} {F : Spacetime}

def stationary (ι : Type*) [Fintype ι] (h : 0 < r) : Law ι r where
  A := fun _ _ _ _ => 0
  B := fun _ _ => 0
  radius := h
  regularA := fun _ _ _ => Coeff.const _ _
  regularB := fun _ => Coeff.const _ _
  zero := fun _ => rfl
  symmetric := fun _ _ _ _ _ => rfl

def still (U : Field ι) : Column ι := fun i y => U i y.2

def applyState (f : κ → State ι → ℝ) (U : Field ι) : Field κ :=
  fun i => f i ∘ atPoint U

lemma static_solution (hr : 0 < r) (T : ℝ) (p : Space) (b : ℝ)
    (h : Slice R U) (hb : ∀ x, ‖atPoint U x‖ ≤ r) :
    Solves (stationary ι hr) T p b (still U) := by
  refine ⟨fun i z _ => (h.smooth i).contDiffAt.comp (f:=Prod.snd) z contDiffAt_snd,
    fun z _ => hb z.2,fun z _ i => ?_⟩
  simp [td,act,still,Law.freeze,stationary]

lemma iter_spatial (h : Regular T p R F) (hz : z ∈ cyl T p R) (w : Word) :
    iter (w.map some) F z = piece w F z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih =>
    have he : iter (w.map some) F =ᶠ[𝓝 z] piece w F := by
      filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
      exact ih hy
    rw [List.map_cons,iter,del_congr _ he,del_space (smooth_piece (h _ hz) w)]
    rfl

lemma regular_still {f : Scalar} (h : ContDiff ℝ ∞ f) (T : ℝ) (p : Space) (R : ℝ) :
    Regular T p R (fun z => f z.2) :=
  fun z _ => h.contDiffAt.comp (f:=Prod.snd) z contDiffAt_snd

lemma iter_still {f : Scalar} (h : ContDiff ℝ ∞ f) (w : Word) (x : Space) :
    iter (w.map some) (fun z => f z.2) (0,x) = jet w f x :=
  iter_spatial (regular_still h 1 x 1) (by simp [cyl]) w

def JetDifference (m : ℕ) (d : ℝ) (U V : Field ι) (x : Space) : Prop :=
  ∀ i (w : Word), w.length ≤ m → |jet w (U i) x - jet w (V i) x| ≤ d

variable {m : ℕ}

lemma SmallSlice.state (h : SmallSlice m R r U) (hr : 0 ≤ r) (x : Space) :
    ‖atPoint U x‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).mpr fun i => h.2 i [] (Nat.zero_le _) x

omit [Fintype ι] in
lemma SmallSlice.weaken (h : SmallSlice m R r U) {n : ℕ} {s : ℝ} (hn : n ≤ m) (hs : r ≤ s) :
    SmallSlice n R s U :=
  ⟨h.1,fun i w hw x => (h.2 i w (hw.trans hn) x).trans hs⟩


end Wave
end Vacuum.Repair
