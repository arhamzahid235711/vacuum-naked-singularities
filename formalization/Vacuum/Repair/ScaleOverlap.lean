module

public import Vacuum.Repair.PhysicalOverlap

/-!
# Every pair of normalized charts over one smooth datum has exact null and metric agreement
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def world (r : ℝ) (p : Space) (z : Event) := hom r (r • p) z

def transition (r : ℝ) (p : Space) (t : ℝ) (q : Space) :=
  hom (r/t) ((r/t) • p - q)

variable {D : Data} {p q : Space} {r t T T' R R' e d : ℝ}
    {M N : Lorentz} {m n : ℕ} {z : Event}

lemma world_point (r : ℝ) (p : Space) (z : Event) :
    (world r p z).2 = point r p z.2 := by
  rw [world,hom_space,point,smul_add]

lemma change_point (ht : 0 < t) (r : ℝ) (p q x : Space) :
    point r p x = point t q ((r/t) • x + ((r/t) • p-q)) := by
  unfold point
  rw [add_assoc,sub_add_cancel,← smul_add,smul_smul,mul_div_cancel₀ _ ht.ne']

lemma world_transition (ht : 0 < t) (r : ℝ) (p q : Space) (z : Event) :
    world t q (transition r p t q z) = world r p z := by
  apply Prod.ext
  · simp only [world,hom_time,transition,← mul_assoc,mul_div_cancel₀ _ ht.ne']
  rw [world_point,world_point,transition,hom_space,← change_point ht]

lemma zoom_matching (hd : D.Smooth) (ht : 0 < t) (r : ℝ) (p q : Space) (R R' : ℝ) :
    Matching (r/t) ((r/t) • p-q) 0 R 0 R' (zoom r p D) (zoom t q D) :=
  fun x _ _ => same_zoom hd (div_mul_cancel₀ _ ht.ne') (change_point ht r p q x)

theorem Realized.transition_eq (h : Realized m T R e (zoom r p D) M)
    (k : Realized n T' R' d (zoom t q D) N) (hd : D.Smooth) (hr : 0 < r) (ht : 0 < t)
    (hz : pack z ∈ M.domain) (hw : pack (transition r p t q z) ∈ N.domain) :
    M.g (pack z) = N.g (pack (transition r p t q z)) :=
  h.overlap k (div_pos hr ht) (zoom_matching hd ht r p q R R') hz hw

theorem Realized.isometry (h : Realized m T R e (zoom r p D) M)
    (k : Realized n T' R' d (zoom t q D) N) (hd : D.Smooth) (hr : 0 < r) (ht : 0 < t)
    (hz : pack z ∈ M.domain) (hw : pack (transition r p t q z) ∈ N.domain) (u v : Vec) :
    t^2 * N.g (pack (transition r p t q z)) ((r/t) • u) ((r/t) • v) =
      r^2 * M.g (pack z) u v := by
  rw [← h.transition_eq k hd hr ht hz hw,map_smul,map_smul]
  change t^2 * ((r/t) * ((r/t) * M.g (pack z) u v)) = _
  field_simp

end Einstein
end Vacuum.Repair
