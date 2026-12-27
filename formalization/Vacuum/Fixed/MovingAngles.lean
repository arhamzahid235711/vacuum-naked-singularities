module

public import Vacuum.Fixed.JointJets
public import Vacuum.Fixed.TrialLimit
import Mathlib.Tactic.Linarith

/-!
# Moments of the marked curls with a varying angular chart

Work on a compact set of the parameters at the lower orders.
Joint continuity on this set times the closed meridian implies
uniform convergence on heights. Each physical moment therefore
converges, including after a change of height.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Fixed.Zonal

variable {X : Type*} [PseudoMetricSpace X] {S : Set X}

theorem compact_uniform {f : X → ℝ → ℝ} (hs : IsCompact S)
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (S ×ˢ heights)) {x : X} (hx : x ∈ S) :
    TendstoUniformlyOn f (f x) (𝓝[S] x) heights := by
  have hu := (hs.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x hd)] with y hy he t ht
  apply h (x,t) ⟨hx,ht⟩ (y,t) ⟨hy,ht⟩
  rw [Prod.dist_eq]
  exact max_lt (by exact (dist_comm x y).trans_lt he) (by simpa)

theorem compact_moment {f : X → ℝ → ℝ} (hs : IsCompact S)
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (S ×ˢ heights)) (i : ℕ) :
    ContinuousOn (fun x => moment (f x) i) S := by
  have hc (x) (hx : x ∈ S) : ContinuousOn (f x) heights :=
    hf.comp (f := fun t => (x,t)) (by fun_prop) (fun _ ht => ⟨hx,ht⟩)
  intro x hx
  exact moment_limit (hc x hx) (eventually_mem_nhdsWithin.mono hc)
    (compact_uniform hs hf hx) i

/-- Only the lower-order scalar geometry, height map and the
recording of the weighted response on synthesized fields. -/
structure Moving (k : ℕ) (S : Set X) (T : X → Charts)
    (g : X → Profile) (r : X → Relabel) : Prop where
  scalar : ∃ c : X → Coeff, ContinuousOn c S ∧
    ∀ x ∈ S, (g x).Regular ∧ (g x).Even ∧ Represents (k+1) (c x) (g x).φ
  map : ∀ x ∈ S, (r x).Regular
  joint : ContinuousOn (fun p : X × ℝ => (r p.1).F p.2) (S ×ˢ heights)
  first : ∀ x ∈ S, ∀ v,
    Represents k ((T x).markedA v) ((g x).A (synthTwist k v) ∘ (r x).F)
  second : ∀ x ∈ S, ∀ v,
    Represents k ((T x).markedB v) ((g x).B (synthTwist k v) ∘ (r x).F)

/-- Evaluated on a lower-order input w, already divided by a
single spectral weight. -/
def movedA (k : ℕ) (g : X → Profile) (r : X → Relabel)
    (p : X × Coeff) := (g p.1).A (synthTwist (k-1) p.2) ∘ (r p.1).F

def movedB (k : ℕ) (g : X → Profile) (r : X → Relabel)
    (p : X × Coeff) := (g p.1).B (synthTwist (k-1) p.2) ∘ (r p.1).F

namespace Moving
variable {k : ℕ} {T : X → Charts} {g : X → Profile} {r : X → Relabel}
    (h : Moving k S T g r)
include h

theorem joint_curl (hk : 8 ≤ k) (K : Set Coeff) :
    ContinuousOn (fun p : (X × Coeff) × ℝ => movedA k g r p.1 p.2)
      ((S ×ˢ K) ×ˢ heights) ∧
    ContinuousOn (fun p : (X × Coeff) × ℝ => movedB k g r p.1 p.2)
      ((S ×ˢ K) ×ˢ heights) := by
  obtain ⟨c,hc,hg⟩ := h.scalar
  let W := (S ×ˢ K) ×ˢ heights
  let a (p : (X × Coeff) × ℝ) := (r p.1.1).F p.2
  have ha : ContinuousOn a W :=
    h.joint.comp (s := W) (f := fun p : (X × Coeff) × ℝ => (p.1.1,p.2)) (by fun_prop)
      (fun _ hp => ⟨hp.1.1,hp.2⟩)
  have hi : MapsTo a W heights := fun _ hp => (h.map _ hp.1.1).maps hp.2
  have hs : ContinuousOn (fun p => c p.1.1) W :=
    hc.comp (s := W) (f := fun p : (X × Coeff) × ℝ => p.1.1) (by fun_prop) (fun _ hp => hp.1.1)
  have hm : JointProfile W a (fun p => g p.1.1) :=
    joint_profile (m := k+1) (by omega) hs ha hi (fun _ hp => hg _ hp.1.1)
  have hv : ContinuousOn (fun p => p.1.2) W := by fun_prop
  exact joint_curls hm (joint_twist (k := k-1) (by omega) hv ha hi) ha

theorem moments (hk : 8 ≤ k) (hs : IsCompact S) {K : Set Coeff} (hu : IsCompact K) (n : ℕ) :
    ContinuousOn (fun p => moment (movedA k g r p) n) (S ×ˢ K) ∧
    ContinuousOn (fun p => moment (movedB k g r p) n) (S ×ˢ K) :=
  ⟨compact_moment (hs.prod hu) (h.joint_curl hk K).1 n,
    compact_moment (hs.prod hu) (h.joint_curl hk K).2 n⟩

theorem record (hk : 8 ≤ k) {x : X} (hx : x ∈ S) (v : Coeff) :
    Represents k ((T x).markedA v) (movedA k g r (x,lower 1 v)) ∧
    Represents k ((T x).markedB v) (movedB k g r (x,lower 1 v)) := by
  have he : synthTwist (k-1) (lower 1 v) = synthTwist k v := by
    rw [← synth_lower,Nat.sub_add_cancel (by omega)]
  dsimp only [movedA,movedB]
  rw [he]
  exact ⟨h.first x hx v,h.second x hx v⟩

end Moving
end Vacuum.Fixed.Zonal
