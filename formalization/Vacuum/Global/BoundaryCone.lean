module

public import Vacuum.Global.EmbeddedFlow

/-!
# Attaching the cone by a timelike chart
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace Vacuum.Global.Cone

variable {X Y B C E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  [TopologicalSpace C] [NormedAddCommGroup E] {a : X → B} {b : Y → C} {f : Half E → B}

/-- The attached cone is the image at proper time zero. -/
structure Marked (a : X → B) (E : Type*) [NormedAddCommGroup E] where
  incl : IsOpenEmbedding a
  chart : OpenPartialHomeomorph (Half E) B
  cone : ∀ x, toCone x ∈ chart.source
  all : ∀ q, q ∈ range a ∨ q ∈ range (base chart)
  disjoint : Disjoint (range a) (range (base chart))

theorem Flow.marked [ProperSpace E] [T2Space B] [SecondCountableTopology B]
    [WeaklyLocallyCompactSpace X] (F : Flow f) (ha : IsOpenEmbedding a)
    (hd : ∀ q, q ∈ range a ∨ q ∈ range (base f)) (hj : Disjoint (range a) (range (base f))) :
    ∃ P : Marked a E, (⇑P.chart) = f := by
  let : WeaklyLocallyCompactSpace B := F.local_compact ha hd
  obtain ⟨e,hs,he⟩ := F.embedded
  rw [← he] at hd hj
  exact ⟨⟨ha,e,hs,hd,hj⟩,he⟩

namespace Marked
variable (P : Marked a E) (Q : Marked b E)

def mark := range (base P.chart)

def identify := P.chart.symm.trans Q.chart

theorem identifies (x : E) :
    P.identify Q (P.chart (toCone x)) = Q.chart (toCone x) :=
  congrArg Q.chart (P.chart.left_inv (P.cone x))

theorem attachment : Attachment a b P.mark (P.identify Q) where
  left := P.incl
  right := Q.incl
  decompose := P.all
  disjoint := P.disjoint
  source := by
    rintro _ ⟨x,rfl⟩
    refine ⟨P.chart.map_source (P.cone x),?_⟩
    change P.chart.symm (P.chart (toCone x)) ∈ Q.chart.source
    rw [P.chart.left_inv (P.cone x)]
    exact Q.cone _
  boundary := by
    rintro _ ⟨x,rfl⟩ h
    change P.identify Q (P.chart (toCone x)) ∈ range b at h
    rw [P.identifies Q x] at h
    exact Set.disjoint_left.mp Q.disjoint h ⟨x,rfl⟩

def x (q : B) := (P.chart.symm q).2
def τ (q : B) : ℝ := (P.chart.symm q).1
def t (q : B) := ‖P.x q‖ + P.τ q

theorem x_at {z : Half E} (hz : z ∈ P.chart.source) : P.x (P.chart z) = z.2 :=
  congrArg Prod.snd (P.chart.left_inv hz)

theorem τ_at {z : Half E} (hz : z ∈ P.chart.source) : P.τ (P.chart z) = z.1 :=
  congrArg (fun u : Half E => (u.1:ℝ)) (P.chart.left_inv hz)

theorem xc : ContinuousOn P.x P.chart.target := P.chart.symm.continuousOn.snd

theorem τc : ContinuousOn P.τ P.chart.target :=
  NNReal.continuous_coe.comp_continuousOn P.chart.symm.continuousOn.fst

theorem tc : ContinuousOn P.t P.chart.target := P.xc.norm.add P.τc

theorem τ_nonneg (q : B) : 0 ≤ P.τ q := NNReal.coe_nonneg _

theorem nonneg (q : B) : ‖P.x q‖ ≤ P.t q := le_add_of_nonneg_right (P.τ_nonneg _)

theorem marked (x : E) : P.t (P.chart (toCone x)) = ‖x‖ := by
  rw [t,P.x_at (P.cone x),P.τ_at (P.cone x)]
  simp [toCone]

theorem strict (u : X) (hu : a u ∈ P.chart.target) : 0 < P.τ (a u) := by
  by_contra! ht
  have hz := le_antisymm ht (P.τ_nonneg _)
  have he : P.chart.symm (a u) = toCone (P.x (a u)) :=
    Prod.ext (NNReal.eq hz) rfl
  have h := P.chart.right_inv hu
  rw [he] at h
  exact Set.disjoint_left.mp P.disjoint (mem_range_self u) ⟨_,h⟩

theorem inside {z : Half E} (hz : z ∈ P.chart.source) (ht : 0 < z.1) :
    P.chart z ∈ range a := by
  rcases P.all (P.chart z) with h|⟨x,hx⟩
  · exact h
  have he := P.chart.injOn (P.cone x) hz hx
  exact (ht.ne (congrArg Prod.fst he)).elim

end Marked
end Vacuum.Global.Cone
