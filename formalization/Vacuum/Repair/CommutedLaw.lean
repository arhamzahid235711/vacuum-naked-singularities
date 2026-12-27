module

public import Vacuum.Repair.WaveLaw

/-!
# Commuting the actual finite-difference system at arbitrary orders
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι Ω : Type*} [Fintype ι] {p : ℕ} {R r M : ℝ} {U : Field ι} (L : Law ι r)

omit [Fintype ι] in
lemma Controlled.sum_sub {e : Ω → ℝ} (s : Finset ι) (F G : ι → Fields Ω)
    (h : ∀ i ∈ s, Controlled e (F i - G i)) :
    Controlled e ((fun q x => ∑ i ∈ s, F i q x) - (fun q x => ∑ i ∈ s, G i q x)) := by
  have he : ((fun q x => ∑ i ∈ s, F i q x) - (fun q x => ∑ i ∈ s, G i q x)) =
      (fun q x => ∑ i ∈ s, (F i-G i) q x) := by
    funext q x
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  rw [he]
  exact Controlled.sum _ _ h

lemma Controlled.test {e : Ω → ℝ} {F : Fields Ω} (h : Controlled e F) (q : Ω) : Test (F q) := by
  obtain ⟨_,_,hh⟩ := h
  exact (hh q).toTest

namespace Law
open Batch

def grouped (i j : ι) : Fields (Batch ι p R r M) :=
  fun q x => ∑ k, transport (L.A k i j) k j q x

def principalGroup (i j : ι) (w : Word) : Fields (Batch ι p R r M) :=
  fun q x => ∑ k, principal (L.A k i j) k j w q x

lemma grouped_nice (i j : ι) : Nice (Ω := Batch ι p R r M) (L.grouped i j) :=
  fun q => ContDiff.sum (s := Finset.univ)
    fun k _ => transport_nice (L.regularA k i j) k j q

lemma leading_crude (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length ≤ p)
    (i : ι) : Controlled (Ω := Batch ι p R r M) crudeScale (L.leading i w) :=
  Controlled.sum Finset.univ (fun j => L.principalGroup i j w) fun j _ =>
    Controlled.sum Finset.univ (fun k => principal (L.A k i j) k j w) fun k _ =>
      principal_crude hp hR (L.regularA k i j) k j w hw

theorem comm_group (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length ≤ p)
    (i j : ι) : Controlled (Ω := Batch ι p R r M) energyScale
      (partJet w (L.grouped i j)-L.principalGroup i j w) := by
  unfold grouped
  rw [partJet_sum Finset.univ (fun k => transport (L.A k i j) k j)
    (fun k _ => transport_nice (L.regularA k i j) k j)]
  exact Controlled.sum_sub Finset.univ (fun k => partJet w (transport (L.A k i j) k j))
    (fun k => principal (L.A k i j) k j w) (fun k _ =>
      local_commutator hp hR (L.regularA k i j) k j w hw)

theorem comm_first (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length ≤ p)
    (i : ι) : Controlled (Ω := Batch ι p R r M) energyScale
      (partJet w (L.firstOrder i) - L.leading i w) := by
  change Controlled energyScale (partJet w (fun q x => ∑ j, L.grouped i j q x) -
    L.leading i w : Fields (Batch ι p R r M))
  rw [partJet_sum Finset.univ (L.grouped i) (fun j _ => L.grouped_nice i j)]
  exact Controlled.sum_sub Finset.univ (fun j => partJet w (L.grouped i j))
    (fun j => L.principalGroup i j w) (fun j _ => L.comm_group hp hR w hw i j)

theorem comm_action (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length ≤ p)
    (i : ι) : Controlled (Ω := Batch ι p R r M) energyScale
      (partJet w (L.action i) - L.leading i w) := by
  rw [L.action_eq,partJet_add (L.firstOrder_nice i) (local_nice (L.regularB i)),
    add_sub_right_comm]
  exact (L.comm_first hp hR w hw i).add (local_source hp hR (L.regularB i) (L.zero i) w hw)

theorem action_crude (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length ≤ p)
    (i : ι) : Controlled (Ω := Batch ι p R r M) crudeScale (partJet w (L.action i)) := by
  have hh := ((L.comm_action (M := M) hp hR w hw i).mono scale_le).add
    (L.leading_crude hp hR w hw i)
  rwa [sub_add_cancel] at hh

end Law

end Wave
end Vacuum.Repair
