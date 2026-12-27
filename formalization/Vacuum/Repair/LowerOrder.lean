module

public import Vacuum.Repair.LinearResidual

/-!
# Closing the first-order estimate for any locally controlled wave remainder
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {T R c t b : ℝ} {p : Space} {z : Event}
    {B : DriftField} {C : SpatialField} {U : Column ι} {F G : Spacetime}

def Lower (T : ℝ) (p : Space) (R : ℝ) (C : SpatialField) (U : Column ι) (F : Spacetime) : Prop :=
  ∀ t < T, ∀ b < R, Dominated (cyl t p b) (magnitude (liftedState C U)) F

namespace Lower

lemma component (T : ℝ) (p : Space) (R : ℝ) (C : SpatialField) (U : Column ι) (i : Node ι) :
    Lower T p R C U (liftedState C U i) :=
  fun _ _ _ _ => ⟨1,zero_le_one,fun z _ => by
    rw [one_mul]
    exact state_component (evaluate (liftedState C U) z) i⟩

lemma field (T : ℝ) (p : Space) (R : ℝ) (C : SpatialField) (U : Column ι) (i : ι) :
    Lower T p R C U (U i) := component T p R C U (i,fieldSlot)

lemma time (T : ℝ) (p : Space) (R : ℝ) (C : SpatialField) (U : Column ι) (i : ι) :
    Lower T p R C U (td (U i)) := component T p R C U (i,rateSlot)

lemma congr (h : Lower T p R C U F) (he : ∀ y ∈ cyl T p R, F y = G y) : Lower T p R C U G :=
  fun _ ht _ hb => (h _ ht _ hb).congr (fun _ hy => he _ (cyl_subset ht.le hb.le hy))

lemma add (h : Lower T p R C U F) (k : Lower T p R C U G) : Lower T p R C U (F+G) :=
  fun _ ht _ hb => (h _ ht _ hb).add (k _ ht _ hb)

lemma sub (h : Lower T p R C U F) (k : Lower T p R C U G) : Lower T p R C U (F-G) :=
  fun _ ht _ hb => (h _ ht _ hb).sub (k _ ht _ hb)

lemma mul (h : Lower T p R C U F) (k : Regular T p R G) : Lower T p R C U (F*G) :=
  fun _ ht _ hb => (h _ ht _ hb).mul (k.bounded ht hb)

lemma mul_left (h : Lower T p R C U F) (k : Regular T p R G) : Lower T p R C U (G*F) :=
  fun _ ht _ hb => (h _ ht _ hb).mul_left (k.bounded ht hb)

lemma sum {κ : Type*} [Fintype κ] (f : κ → Spacetime) (h : ∀ i, Lower T p R C U (f i)) :
    Lower T p R C U (fun z => ∑ i, f i z) :=
  fun _ ht _ hb => Dominated.sum f (fun i => h i _ ht _ hb)

end Lower

namespace Causal

variable (h : Causal T p R c B C)
include h

lemma lower_along (U : Column ι) (i : ι) (d : Beam) :
    Lower T p R C U (along d (U i)) := by
  apply ((Lower.component T p R C U (i,beamSlot d)).mul_left (h.reciprocal_reg d)).congr
  intro z hz
  change (multiplier (C z) d)⁻¹ * (multiplier (C z) d * along d (U i) z) = _
  exact inv_mul_cancel_left₀ ((h.positive _ hz).positive d).ne' _

lemma lower_space (U : Column ι) (i : ι) (k : Index) :
    Lower T p R C U (sd k (U i)) := axis_along k _ ▸ h.lower_along U i (.inl k)

lemma lower_gradient (U : Column ι) (i : ι) (k : Axis) :
    Lower T p R C U (fun z => gradient U z k i) := by
  cases k with
  | none => exact Lower.time T p R C U i
  | some j => exact h.lower_space U i j

lemma lower_residual (hu : ∀ i, Regular T p R (U i))
    (hl : ∀ i, Lower T p R C U (fun z => wave (B z) (C z) (U i) z)) :
    ∀ a, Lower T p R C U (residual B C U a) := by
  rintro ⟨i,_|(_|d)⟩
  · exact (Lower.time T p R C U i).congr (fun _ _ => (residual_field ..).symm)
  · have hd := Lower.sum (fun d => along d (speedField C d) * liftedState C U (i,beamSlot d))
      fun d => (Lower.component _ _ _ _ _ _).mul_left (h.directional d)
    exact ((hl i).sub hd).congr (fun _ hz => (h.residual_rate hu hz i).symm)
  exact ((h.lower_along U i d).mul_left (h.multiplier_reg d).time).congr
    (fun _ hz => (h.residual_beam hu hz i d).symm)

end Causal

end Hyper
end Vacuum.Repair
