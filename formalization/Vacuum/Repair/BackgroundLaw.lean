module

public import Vacuum.Repair.HadamardFTC

/-!
# A quasilinear symmetric system in an arbitrary smooth background
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

open Vacuum.Cylinder

structure Quasi (ι : Type) where
  A : Index → ι → ι → Event × State ι → ℝ
  F : ι → Event × State ι → ℝ

namespace Quasi

variable {ι : Type} [Fintype ι] {Q : Quasi ι} {p : Event}

def smooth (Q : Quasi ι) (w : Event × State ι) : Prop :=
  (∀ k i j, ContDiffAt ℝ ∞ (Q.A k i j) w ∧ Q.A k i j w = Q.A k j i w) ∧
    ∀ i, ContDiffAt ℝ ∞ (Q.F i) w

def regular (Q : Quasi ι) (p : Event) : Prop :=
  (∀ᶠ w in 𝓝 (p,(0 : State ι)), Q.smooth w) ∧
    ∀ᶠ z in 𝓝 p, ∀ i, Q.F i (z,0) = 0

def linear (Q : Quasi ι) : System ι := ⟨Q.A,fun i j => row (Q.F i) j⟩

def rhs (Q : Quasi ι) (p : Event) (U : Wave.Field ι) (i : ι) (x : Space) :=
  (∑ j, ∑ k, Q.A k i j (p,atPoint U x) * diff k (U j) x) +
    Q.F i (p,atPoint U x)

def exactAt (Q : Quasi ι) (w : Event × State ι) :=
  ∀ i, Q.linear.source w.1 w.2 i = Q.F i w

theorem regular.linearization (h : Q.regular p) :
    Q.linear.localAt p ∧ ∀ᶠ w in 𝓝 (p,(0 : State ι)), Q.exactAt w := by
  have hg := eventually_all.mpr fun i => factor_zero
    (h.1.mono fun _ hw => hw.2 i) (h.2.mono fun _ hw => hw i)
  exact ⟨(h.1.and hg).mono fun _ hw => ⟨hw.1.1,fun i => (hw.2 i).1⟩,
    hg.mono fun _ hw i => (hw i).2⟩

theorem regular.linear (h : Q.regular p) : Q.linear.localAt p := h.linearization.1

theorem tube {K : Set Event} (hK : IsCompact K)
    {P : Event × State ι → Prop} (h : ∀ q ∈ K, ∀ᶠ w in 𝓝 (q,(0 : State ι)), P w) :
    ∃ δ > (0:ℝ), ∀ q ∈ K, ∀ z : Event, dist z q < δ → ∀ u : State ι, ‖u‖ < δ → P (z,u) := by
  let S := K ×ˢ ({0} : Set (State ι))
  have hS : IsCompact S := hK.prod isCompact_singleton
  have hs : S ⊆ interior {w | P w} := by
    rintro ⟨q,u⟩ ⟨hq,rfl : u = 0⟩
    exact mem_interior_iff_mem_nhds.mpr (h q hq)
  obtain ⟨δ,hδ,hx⟩ := hS.exists_thickening_subset_open isOpen_interior hs
  refine ⟨δ,hδ,fun q hq z hz u hu => interior_subset (hx (mem_thickening_iff.mpr
    ⟨(q,0),⟨hq,rfl⟩,?_⟩))⟩
  simp only [Prod.dist_eq (α:=Event),dist_zero_right,max_lt_iff]
  exact ⟨hz,hu⟩

end Quasi
end LocalWave
end Vacuum.Repair
