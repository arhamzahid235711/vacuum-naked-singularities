module

public import Vacuum.Repair.FiniteBackground

/-!
# Spacetime chain rules on the spatial jet of a variable quasilinear solution
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {w : Base (Layer ι)} {f : Base ι → ℝ}
    {Q : Quasi ι} {Y : Column ι} {z : Event} {D : Set Event}

def forget (w : Base (Layer ι)) : Base ι := (w.1,layerPart w.2 none)

lemma forget_smooth : ContDiff ℝ ∞ (forget (ι:=ι)) :=
  contDiff_fst.prodMk ((part_smooth ι none).comp contDiff_snd)

namespace Quasi

def velocity (Q : Quasi ι) (d : Axis) (w : Base (Layer ι)) : State ι :=
  match d with
  | none => fun i => (∑ j, ∑ k, Q.A k i j (forget w) * w.2 (some k,j)) +
      Q.F i (forget w)
  | some k => layerPart w.2 (some k)

def chain (Q : Quasi ι) (d : Axis) (f : Base ι → ℝ) (w : Base (Layer ι)) :=
  fderiv ℝ f (forget w) (direction d,Q.velocity d w)

def tangent (Q : Quasi ι) : Quasi (Layer ι) where
  A := fun k i j w => principalLayer (Q.matrix (forget w)) k i j
  F := fun i w => match i.1 with
    | none => Q.F i.2 (forget w)
    | some l => (∑ j, ∑ k, Q.chain (some l) (Q.A k i.2 j) w * w.2 (some k,j)) +
      Q.chain (some l) (Q.F i.2) w

lemma smooth.velocity (h : Q.smooth (forget w)) (d : Axis) :
    ContDiffAt ℝ ∞ (Q.velocity d) w := by
  cases d with
  | some k => exact ((part_smooth ι (some k)).comp contDiff_snd).contDiffAt
  | none =>
    exact contDiffAt_pi.mpr fun i =>
      (ContDiffAt.sum (s:=Finset.univ) fun j _ => ContDiffAt.sum (s:=Finset.univ) fun k _ =>
        (((h.1 k i j).1.comp w forget_smooth.contDiffAt).mul
          ((contDiff_apply ℝ (fun _ => ℝ) (some k,j)).comp contDiff_snd).contDiffAt)).add
      ((h.2 i).comp w forget_smooth.contDiffAt)

lemma smooth.chain (h : Q.smooth (forget w)) (hf : ContDiffAt ℝ ∞ f (forget w)) (d : Axis) :
    ContDiffAt ℝ ∞ (Q.chain d f) w :=
  (((hf.fderiv_right (m:=∞) (by simp)).comp w forget_smooth.contDiffAt).clm_apply
    (contDiffAt_const.prodMk (h.velocity d)))

lemma smooth.tangent (h : Q.smooth (forget w)) : Q.tangent.smooth w := by
  constructor
  · intro k i j
    constructor
    · by_cases he : i.1 = j.1
      · rw [show Q.tangent.A k i j = Q.A k i.2 j.2 ∘ forget by
          funext; simp [Quasi.tangent,principalLayer,he,matrix]]
        exact (h.1 ..).1.comp w forget_smooth.contDiffAt
      rw [show Q.tangent.A k i j = (fun _ => 0) by
        funext; simp [Quasi.tangent,principalLayer,he]]
      exact contDiffAt_const
    simp only [Quasi.tangent,principalLayer,matrix,(h.1 k i.2 j.2).2,eq_comm (a:=i.1) (b:=j.1)]
  rintro ⟨_|l,i⟩
  · exact (h.2 i).comp w forget_smooth.contDiffAt
  exact (ContDiffAt.sum (s:=Finset.univ) fun j _ => ContDiffAt.sum (s:=Finset.univ) fun k _ =>
    (h.chain (h.1 k i j).1 (some l)).mul
      ((contDiff_apply ℝ (fun _ => ℝ) (some k,j)).comp contDiff_snd).contDiffAt).add
    (h.chain (h.2 i) (some l))

lemma Solution.velocity (h : Q.Solution D Y) (hz : z ∈ D) (d : Axis) :
    Hyper.gradient Y z d = Q.velocity d (record (enrich Y) z) := by
  cases d with
  | some k => rfl
  | none => exact funext (h.solve z hz)

lemma Solution.chain (h : Q.Solution D Y) (hz : z ∈ D)
    (hf : ContDiffAt ℝ ∞ f (record Y z)) (d : Axis) :
    del d (f ∘ record Y) z = Q.chain d f (record (enrich Y) z) := by
  rw [del_chain (fun i => h.regular i z hz) hf,h.velocity hz]
  rfl

lemma Solution.spatial (h : Q.Solution D Y) (hz : z ∈ D)
    (hf : ContDiffAt ℝ ∞ f (record Y z)) (k : Index) :
    sd k (f ∘ record Y) z = Q.chain (some k) f (record (enrich Y) z) :=
  (del_space (hf.comp z (smooth_record fun i => h.regular i z hz)) k).symm.trans (h.chain hz hf _)

end Quasi
end LocalWave
end Vacuum.Repair

