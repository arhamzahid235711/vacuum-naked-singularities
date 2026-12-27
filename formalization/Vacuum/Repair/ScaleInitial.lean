module

public import Vacuum.Repair.ScaleHarmonic

/-!
# Initial positions and all harmonic velocities commute with changes of physical scale
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

structure SameJets (s : ℝ) (A B : Data) (x y : Space) : Prop where
  metric : A.g x = B.g y
  curvature : ∀ i j, A.K x i j = s * B.K y i j
  first : ∀ l i j, A.first l i j x = s * B.first l i j y

variable {s r t : ℝ} {A B D : Data} {x y p q : Space}

lemma same_zoom (hd : D.Smooth)
    (hs : s*t = r) (he : point r p x = point t q y) :
    SameJets s (zoom r p D) (zoom t q D) x y := by
  constructor
  · change D.g (point r p x) = D.g (point t q y)
    rw [he]
  · intro i j
    change r * D.K (point r p x) i j = s * (t * D.K (point t q y) i j)
    rw [he,← mul_assoc,hs]
  intro l i j
  rw [zoom_first hd,zoom_first hd,he,← mul_assoc,hs]

namespace SameJets
variable (h : SameJets s A B x y)
include h

lemma positions : spatialBlock (row (sample A) x) = spatialBlock (row (sample B) y) := by
  funext k
  rcases k with ⟨i,j⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;> try rfl
  rename_i i j
  change A.g x i j - eucl i j = B.g y i j - eucl i j
  rw [h.metric]

lemma raised (i j : Index) :
    raised3 i j (row (sample A) x) = raised3 i j (row (sample B) y) := by
  rw [raised3,raised3,h.positions]

lemma lapse : rate00 (row (sample A) x) = s * rate00 (row (sample B) y) := by
  simp only [rate00,h.raised,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change 2 * (raised3 i j (row (sample B) y) * A.K x i j) =
    s * (2 * (raised3 i j (row (sample B) y) * B.K y i j))
  rw [h.curvature]
  ring

lemma shift (l : Index) :
    rate0i l (row (sample A) x) = s * rate0i l (row (sample B) y) := by
  simp only [rate0i,h.raised,sample_christ,h.first,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma velocities (i : Entry) :
    rateBlock (row (sample A) x) i = s * rateBlock (row (sample B) y) i := by
  rcases i with ⟨i,j⟩
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact h.lapse
  · exact h.shift _
  · exact h.shift _
  rename_i i j
  change -2 * A.K x i j = s * (-2 * B.K y i j)
  rw [h.curvature]
  ring

end SameJets

end Einstein
end Vacuum.Repair
