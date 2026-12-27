module

public import Vacuum.Repair.EnergyProduct

/-!
# Change of variables with a spatial parameter, keeping the full Sobolev order
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Vacuum.Cylinder
open Vacuum.Cylinder.System

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def sample (p : Event) (u : State (Bundle ι)) : Base ι :=
  (p+(time u,position u),fun i => u (.inl i))

def movePoint (q : Event) (ℓ : ℝ) (x : Space) : Event := (q.1,q.2+ℓ • x)

omit [Fintype ι] in
lemma sample_zero (p : Event) : sample p (0 : State (Bundle ι)) = (p,0) := by
  have he : position (0 : State (Bundle ι)) = 0 := by ext; rfl
  simp [sample,time,he]
  rfl

lemma sample_smooth (p : Event) : ContDiff ℝ ∞ (sample (ι:=ι) p) := by
  have ht : ContDiff ℝ ∞ (time (ι:=ι)) := coord _
  exact (contDiff_const.add (ht.prodMk smooth_position)).prodMk
    (contDiff_pi.mpr fun i => coord _)

omit [Fintype ι] in
lemma sample_initial (p q : Event) (ℓ : ℝ) (U : Wave.Field ι) {x : Space} (hx : ‖x‖ ≤ 2) :
    sample p (atPoint (initial (q-p) ℓ 0 U) x) = (movePoint q ℓ x,atPoint U x) := by
  have hg := gate_inside (by norm_num : (0 : ℝ) < 2) hx
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · simp [sample,movePoint,time,atPoint,initial,label,mark,hg]
  ext i
  simp [sample,movePoint,position,atPoint,initial,label,mark,hg]
  ring

def applicable (f : κ → Base ι → ℝ) (p : Event) : Prop :=
  (∀ᶠ w in 𝓝 (p,(0 : State ι)), ∀ j, ContDiffAt ℝ ∞ (f j) w) ∧
    ∀ᶠ z in 𝓝 p, ∀ j, f j (z,0) = 0

def labeled (f : κ → Base ι → ℝ) (p : Event) (j : κ) (i : ι) :=
  row (f j) i ∘ sample p

def impl (f : κ → Base ι → ℝ) (p : Event) (u : State (Bundle ι)) :=
  ∀ j, ∑ i, labeled f p j i u * u (.inl i) = f j (sample p u)

variable {f : κ → Base ι → ℝ} {p : Event}

theorem applicable.linear (hf : applicable f p) :
    ∃ r > (0:ℝ), (∀ j i, Coeff r (labeled f p j i)) ∧
      ∀ u, ‖u‖ ≤ r → impl f p u := by
  have ht := (sample_smooth (ι:=ι) p).continuous.tendsto 0
  rw [sample_zero] at ht
  have he := ht.eventually (eventually_all.mpr fun j =>
    factor_zero (hf.1.mono fun _ hw => hw j) (hf.2.mono fun _ hz => hz j))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp he
  have hn (u : State (Bundle ι)) (hu : ‖u‖ ≤ r/2) : u ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right]
    exact hu.trans_lt (half_lt_self hr)
  refine ⟨r/2,half_pos hr,fun j i => ⟨fun u hu => ?_⟩,fun u hu j => (hb (hn u hu) j).2⟩
  exact ((hb (hn u hu) j).1 i).comp u (sample_smooth p).contDiffAt

variable {m : ℕ}

def costAt (f : κ → Base ι → ℝ) (m : ℕ) (q : Event) (ℓ C : ℝ) : Prop :=
  ∀ U, Slice 4 U → size m U ≤ ℓ →
    ∀ d, 0 < d → d ≤ ℓ →
    ∃ V : Wave.Field κ, Slice 4 V ∧ size m V ≤ C * size m U ∧
      ∀ x, ‖x‖ ≤ 2 → ∀ j, V j x = f j (movePoint q d x,atPoint U x)

end LocalWave
end Vacuum.Repair
