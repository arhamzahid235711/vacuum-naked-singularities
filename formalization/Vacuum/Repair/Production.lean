module

public import Vacuum.Repair.CommutedLaw

/-!
# Cancellation of the highest derivatives in the full coupled system
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

namespace Law
open Batch

variable {ι : Type*} [Fintype ι] {p : ℕ} {R r M : ℝ} (L : Law ι r)

def flux (w : Word) (i j : ι) (k : Index) (q : Batch ι p R r M) :=
  pair (jet w (q.U i)) (principal (L.A k i j) k j w q)

lemma principal_eq (w : Word) (i j : ι) (k : Index) (q : Batch ι p R r M) :
    principal (L.A k i j) k j w q =
      L.row R q.U k i j * central q.τ k (jet w (q.U j)) := by
  rw [← central_jet (q.slice.smooth j)]
  rfl

theorem flux_error (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length ≤ p)
    (i j : ι) (k : Index) :
    Quadratic (Ω := Batch ι p R r M) energyScale
      (fun q => L.flux w i j k q + L.flux w j i k q) := by
  obtain ⟨A,hA,hb⟩ := (local_sup (p := p) (M := M) hR (L.regularA k i j)
    [k] (by simp;omega)).estimate
  refine ⟨A,hA,fun q => ?_⟩
  simp only [flux]
  rw [L.principal_eq,L.principal_eq,L.row_symmetry q.range R k j i]
  have hd : ∀ x, |diff k (L.row R q.U k i j) x| ≤ A := hb q
  have hh := pair_estimate (L.row_smooth q.slice q.range k i j) hd q.pos
    (q.slice.l2 w hw i) (q.slice.l2 w hw j)
  exact hh.trans (le_of_eq (by unfold energyScale; ring))

lemma flux_sum (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length ≤ p)
    (i : ι) (q : Batch ι p R r M) :
    pair (jet w (q.U i)) (L.leading i w q) = ∑ j, ∑ k, L.flux w i j k q := by
  have hf := (q.slice.test i).jets w
  have hh (j : ι) : Controlled (Ω := Batch ι p R r M) crudeScale (L.principalGroup i j w) :=
    Controlled.sum Finset.univ (fun k => principal (L.A k i j) k j w) fun k _ =>
      principal_crude hp hR (L.regularA k i j) k j w hw
  apply (hf.pair_sum Finset.univ (fun j => L.principalGroup i j w q)
    (fun j _ => (hh j).test q)).trans
  apply Finset.sum_congr rfl
  intro j _
  exact hf.pair_sum Finset.univ (fun k => principal (L.A k i j) k j w q)
    (fun k _ => (principal_crude hp hR (L.regularA k i j) k j w hw).test q)

theorem leading_energy (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length ≤ p) :
    Quadratic (Ω := Batch ι p R r M) energyScale
      (fun q => ∑ i, pair (jet w (q.U i)) (L.leading i w q)) := by
  simp_rw [L.flux_sum hp hR w hw]
  apply Quadratic.symmetrize Finset.univ (fun i j q => ∑ k, L.flux w i j k q)
  intro i _ j _
  simp_rw [← Finset.sum_add_distrib]
  exact Quadratic.sum Finset.univ (fun k q => L.flux w i j k q + L.flux w j i k q)
    fun k _ => L.flux_error hp hR w hw i j k

theorem action_energy (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length ≤ p) :
    Quadratic (Ω := Batch ι p R r M) energyScale
      (fun q => ∑ i, pair (jet w (q.U i)) (partJet w (L.action i) q)) := by
  have he (i : ι) := (field_control (R := R) (r := r) (M := M) i w hw).pairing
    (L.comm_action hp hR w hw i)
  have ha := Quadratic.sum Finset.univ (fun i (q : Batch ι p R r M) =>
    pair (jet w (q.U i)) (partJet w (L.action i) q - L.leading i w q)) (fun i _ => he i)
  apply (ha.add (L.leading_energy hp hR w hw)).congr
  intro q
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [((q.slice.test i).jets w).pair_sub_right ((L.action_crude hp hR w hw i).test q)
    ((L.leading_crude hp hR w hw i).test q), sub_add_cancel]

end Law

end Wave
end Vacuum.Repair
