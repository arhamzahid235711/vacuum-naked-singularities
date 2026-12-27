module

public import Vacuum.Repair.Quadratic

/-!
# A symmetric first-order system and the explicit Euler update on the whole spatial chart
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

structure Law (ι : Type*) [Fintype ι] (r : ℝ) where
  A : Index → ι → ι → State ι → ℝ
  B : ι → State ι → ℝ
  radius : 0 < r
  regularA : ∀ k i j, Coeff r (A k i j)
  regularB : ∀ i, Coeff r (B i)
  zero : ∀ i, B i 0 = 0
  symmetric : ∀ k i j u, ‖u‖ ≤ r → A k i j u = A k j i u

variable {ι : Type*} [Fintype ι] {p : ℕ} {R r M : ℝ} {U : Field ι} (L : Law ι r)

namespace Law

def row (R : ℝ) (U : Field ι) (k : Index) (i j : ι) : Scalar :=
  gate (R/2) * (L.A k i j ∘ atPoint U)

def forcing (R : ℝ) (U : Field ι) (i : ι) : Scalar :=
  gate (R/2) * (L.B i ∘ atPoint U)

def rhs (R τ : ℝ) (U : Field ι) : Field ι := fun i =>
  (fun x => ∑ j, ∑ k, L.row R U k i j x * central τ k (U j) x) + L.forcing R U i

def equation (R : ℝ) (U : Field ι) : Field ι := fun i =>
  (fun x => ∑ j, ∑ k, L.row R U k i j x * diff k (U j) x) + L.forcing R U i

def update (R τ s : ℝ) (U : Field ι) := U + (s*τ^2) • L.rhs R τ U

lemma row_symmetry (hu : ∀ x, ‖atPoint U x‖ ≤ r) (R : ℝ) (k : Index) (i j : ι) :
    L.row R U k i j = L.row R U k j i := by
  funext x
  exact congrArg (gate (R/2) x * ·) (L.symmetric k i j _ (hu x))

lemma row_smooth (hU : Slice R U) (hu : ∀ x, ‖atPoint U x‖ ≤ r)
    (k : Index) (i j : ι) : ContDiff ℝ ∞ (L.row R U k i j) :=
  (gate_smooth _).mul ((L.regularA k i j).comp hU hu)

lemma force_smooth (hU : Slice R U) (hu : ∀ x, ‖atPoint U x‖ ≤ r)
    (i : ι) : ContDiff ℝ ∞ (L.forcing R U i) :=
  (gate_smooth _).mul ((L.regularB i).comp hU hu)

lemma rhs_slice (hR : 0 < R) (hU : Slice R U) (hu : ∀ x, ‖atPoint U x‖ ≤ r)
    (τ : ℝ) : Slice R (L.rhs R τ U) := by
  constructor
  · intro i
    apply ContDiff.add _ (L.force_smooth hU hu i)
    exact ContDiff.sum (s := Finset.univ) fun j _ => ContDiff.sum (s := Finset.univ) fun k _ =>
      (L.row_smooth hU hu k i j).mul ((hU.test j).central τ k).smooth
  intro i x hx
  have he := gate_outside (half_pos hR) (x := x) (by linarith)
  simp [rhs,row,forcing,he]

lemma update_slice (hR : 0 < R) (hU : Slice R U) (hu : ∀ x, ‖atPoint U x‖ ≤ r)
    (τ s : ℝ) : Slice R (L.update R τ s U) :=
  hU.add ((L.rhs_slice hR hU hu τ).smul _)

open Batch

def action (i : ι) : Fields (Batch ι p R r M) := fun q => L.rhs R q.τ q.U i

def firstOrder (i : ι) : Fields (Batch ι p R r M) :=
  fun q x => ∑ j, ∑ k, transport (L.A k i j) k j q x

def leading (i : ι) (w : Word) : Fields (Batch ι p R r M) :=
  fun q x => ∑ j, ∑ k, principal (L.A k i j) k j w q x

lemma action_eq (i : ι) :
    (L.action i : Fields (Batch ι p R r M)) = L.firstOrder i + localCoeff (L.B i) := rfl

lemma firstOrder_nice (i : ι) : Nice (Ω := Batch ι p R r M) (L.firstOrder i) :=
  fun q => ContDiff.sum (s := Finset.univ) fun j _ => ContDiff.sum (s := Finset.univ)
    fun k _ => transport_nice (L.regularA k i j) k j q

end Law

end Wave
end Vacuum.Repair
