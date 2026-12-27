module

public import Vacuum.Global.Synchronous
public import Mathlib.Topology.TietzeExtension

/-!
# Local timelike charts on a finite cone segment

Time is nonnegative proper time from the cone. Only the germs at
time zero matter. The parameter space is the same at the vertex.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace Vacuum.Global.Cone

abbrev Half (E : Type*) := ℝ≥0 × E

variable {E B : Type*} [NormedAddCommGroup E] [TopologicalSpace B]

def base (f : Half E → B) (x : E) := f (0,x)

def toCone (x : E) : Half E := (0,x)

def block (R h : ℝ) : Set (Half E) := closedBall 0 h ×ˢ closedBall 0 R

theorem mem_block {z : Half E} {R h : ℝ} :
    z ∈ block R h ↔ (z.1 : ℝ) ≤ h ∧ ‖z.2‖ ≤ R := by
  simp only [block,mem_prod,mem_closedBall,NNReal.dist_eq,NNReal.coe_zero,
    sub_zero,abs_of_nonneg (NNReal.coe_nonneg _),dist_zero_right]

theorem compact_block [ProperSpace E] (R h : ℝ) :
    IsCompact (block R h : Set (Half E)) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

theorem block_inside [ProperSpace E] {W : Set (Half E)} (ho : IsOpen W) (R : ℝ)
    (hs : ∀ x, ‖x‖ ≤ R → toCone x ∈ W) : ∃ h > 0, block R h ⊆ W := by
  have hsub : {(0:ℝ≥0)} ×ˢ closedBall (0:E) R ⊆ W := by
    rintro ⟨t,x⟩ ⟨(rfl : t = 0),hx⟩
    exact hs x (by simpa only [mem_closedBall,dist_zero_right] using hx)
  obtain ⟨U,V,hU,_,hu,hv,hs'⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) ho hsub
  obtain ⟨h,hh,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds (hu (mem_singleton _)))
  exact ⟨h,hh,fun _ hz => hs' ⟨hb hz.1,hv hz.2⟩⟩

/-- The finitely marked cone is a closed embedding. At each point of
it the timelike flow defines a local chart in the attached space. -/
structure Flow (f : Half E → B) : Prop where
  closed : IsClosedEmbedding (base f)
  chart : ∀ x, ∃ e : OpenPartialHomeomorph (Half E) B, toCone x ∈ e.source ∧
    f =ᶠ[𝓝 (toCone x)] e

namespace Flow
variable {f : Half E → B} (F : Flow f)
include F

theorem continuous (x : E) : ContinuousAt f (toCone x) := by
  obtain ⟨e,he,hh⟩ := F.chart x
  exact (e.continuousAt he).congr_of_eventuallyEq hh

theorem local_open (x : E) : ∀ᶠ z in 𝓝 (toCone x), map f (𝓝 z) = 𝓝 (f z) := by
  obtain ⟨e,he,hh⟩ := F.chart x
  filter_upwards [e.open_source.mem_nhds he,eventually_eventually_nhds.mpr hh] with z hz he'
  rw [map_congr (show f =ᶠ[𝓝 z] e from he'),(show f =ᶠ[𝓝 z] e from he').self_of_nhds,
    e.map_nhds_eq hz]

theorem local_inj (x : E) : ∃ U ∈ 𝓝 (toCone x), InjOn f U := by
  obtain ⟨e,he,hh⟩ := F.chart x
  exact ⟨_,inter_mem (e.open_source.mem_nhds he) hh,
    fun p hp q hq h => e.injOn hp.1 hq.1 (hp.2.symm.trans (h.trans hq.2))⟩

theorem finite [T2Space B] [ProperSpace E] (R : ℝ) :
    ∃ h > 0, InjOn f (block R h) := by
  let K := {(0:ℝ≥0)} ×ˢ closedBall (0:E) R
  have he (z : Half E) (hz : z ∈ K) : z = toCone z.2 := Prod.ext hz.1 rfl
  have hk : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hi : InjOn f K := by
    intro p hp q hq h
    rw [he _ hp,he _ hq] at h ⊢
    exact congrArg toCone (F.closed.isEmbedding.injective h)
  obtain ⟨W,ho,hs,hin⟩ := hi.exists_isOpen_superset hk
    (fun z hz => by rw [he z hz]; exact F.continuous _)
    (fun z hz => by rw [he z hz]; exact F.local_inj _)
  obtain ⟨h,hh,hb⟩ := block_inside ho R fun x hx =>
    hs ⟨rfl,by simpa only [toCone,mem_closedBall,dist_zero_right] using hx⟩
  exact ⟨h,hh,hin.mono hb⟩

end Flow
end Vacuum.Global.Cone
