module

public import Vacuum.Repair.WaveBand

/-!
# Construction of the actual symmetric first-order reduction
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {Q : Model ι} {r : ℝ} {u : State (Node ι)}

namespace Suitable
variable (h : Suitable Q u)
include h

lemma speed_pos (d : Beam) : 0 < Q.scale d (position u) := h.positive.positive d

lemma smooth_scale (d : Beam) : ContDiffAt ℝ ∞ (Q.scale d) (position u) :=
  multiplier_regular h.spatial h.positive d

lemma scalar (d : Beam) : ContDiffAt ℝ ∞ (fun w => Q.scale d (position w)) u :=
  (h.smooth_scale d).comp (f:=position) u (smooth_part _).contDiffAt

lemma raw (d : Beam) : ContDiffAt ℝ ∞ (Q.raw d) u :=
  ((h.scalar d).inv (h.speed_pos d).ne').smul (smooth_part _).contDiffAt

lemma variation {W : State (Node ι) → State ι} (d : Beam) (hw : ContDiffAt ℝ ∞ W u) :
    ContDiffAt ℝ ∞ (fun v => Q.variation d (position v) (W v)) u :=
  (((h.smooth_scale d).fderiv_right (m:=∞) (by simp)).comp (f:=position) u
    (smooth_part _).contDiffAt).clm_apply hw

lemma correction (d : Beam) (i : ι) : ContDiffAt ℝ ∞ (Q.correction d i) u :=
  (h.variation d (h.raw d)).mul (contDiffAt_pi.mp (smooth_part (beamSlot d)).contDiffAt i)

lemma smooth_A (k : Index) (i j : Node ι) : ContDiffAt ℝ ∞ (Q.A k i j) u := by
  classical
  change ContDiffAt ℝ ∞ (fun v =>
    if i.1 = j.1 then block (Q.B (position v)) (Q.C (position v)) k i.2 j.2 else 0) u
  by_cases he : i.1 = j.1
  · simp only [he,↓reduceIte]
    exact (regular_block h.shift h.spatial h.positive k i.2 j.2).comp (f := position)
      u (smooth_part _).contDiffAt
  simp only [he,↓reduceIte]
  exact contDiffAt_const

lemma smooth_source (i : Node ι) : ContDiffAt ℝ ∞ (Q.source i) u := by
  rcases i with ⟨i,_|(_|d)⟩
  · exact contDiffAt_pi.mp (smooth_part rateSlot).contDiffAt i
  · exact ((h.force i).comp u smooth_inputs.contDiffAt).sub
      (ContDiffAt.sum (s := Finset.univ) (fun d _ => h.correction d i))
  exact (h.variation (W:=velocity) d (smooth_part _).contDiffAt).mul
    (contDiffAt_pi.mp (h.raw d) i)

end Suitable

namespace Band
variable (H : Band Q r)

def law (H : Band Q r) : Law (Node ι) r where
  A := Q.A
  B := Q.source
  radius := H.radius
  regularA := fun k i j => ⟨fun u hu => (H.valid u hu).smooth_A k i j⟩
  regularB := fun i => ⟨fun u hu => (H.valid u hu).smooth_source i⟩
  zero := Q.source_zero H.background
  symmetric := fun k i j _ _ => blocks_symm _ _ k i j

theorem transmission : H.law.transmission 2 := fun u hu => blocks_signal (H.valid u hu).signal

end Band

end Hyper
end Vacuum.Repair
