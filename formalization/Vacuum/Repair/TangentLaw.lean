module

public import Vacuum.Repair.Layer

/-!
# The differentiated law retains the symmetric symbol and the same state ball
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {r c : ℝ}

namespace Law
variable (L : Law ι r)

def tangentA (k : Index) (i j : Layer ι) (y : State (Layer ι)) :=
  principalLayer (L.symbol (layerPart y none)) k i j

def tangentB (i : Layer ι) (y : State (Layer ι)) : ℝ :=
  match i.1 with
  | none => up (L.B i.2) y
  | some l => (∑ j, ∑ k, differentiate (L.A k i.2 j) l y * y (some k,j)) +
    differentiate (L.B i.2) l y

lemma tangentA_regular (k : Index) (i j : Layer ι) : Coeff r (L.tangentA k i j) := by
  by_cases he : i.1 = j.1
  · rw [show L.tangentA k i j = up (L.A k i.2 j.2) by
      funext; simp [tangentA,principalLayer,he,symbol,up]]
    exact (L.regularA k i.2 j.2).up
  rw [show L.tangentA k i j = (fun _ => 0) by
    funext; simp [tangentA,principalLayer,he]]
  exact Coeff.const ..

lemma tangentB_regular (i : Layer ι) : Coeff r (L.tangentB i) := by
  rcases i with ⟨_|l,i⟩
  · exact (L.regularB i).up
  exact (Coeff.sum (fun j y => ∑ k, differentiate (L.A k i j) l y * y (some k,j)) fun j =>
    Coeff.sum (fun k => differentiate (L.A k i j) l * Wave.read (some k,j))
      (fun k => ((L.regularA k i j).differentiate l).mul (Coeff.read ..))).add
        ((L.regularB i).differentiate l)

lemma tangentB_zero (i : Layer ι) : L.tangentB i 0 = 0 := by
  rcases i with ⟨_|l,i⟩
  · exact L.zero i
  simp [tangentB,differentiate_zero]

lemma tangentA_symmetric (k : Index) (i j : Layer ι) (y : State (Layer ι)) (hy : ‖y‖ ≤ r) :
    L.tangentA k i j y = L.tangentA k j i y := by
  simp only [tangentA,principalLayer,symbol,
    L.symmetric k i.2 j.2 _ ((part_norm y none).trans hy),eq_comm (a:=i.1) (b:=j.1)]

def tangent : Law (Layer ι) r where
  A := L.tangentA
  B := L.tangentB
  radius := L.radius
  regularA := L.tangentA_regular
  regularB := L.tangentB_regular
  zero := L.tangentB_zero
  symmetric := L.tangentA_symmetric

lemma tangent_signal (h : L.transmission c) : L.tangent.transmission c :=
  fun u hu => (h _ ((part_norm u none).trans hu)).layer

end Law

def enrich (Y : Column ι) : Column (Layer ι) := fun i =>
  match i.1 with
  | none => Y i.2
  | some k => sd k (Y i.2)

variable {T R : ℝ} {p : Space} {U : Column ι}

omit [Fintype ι] in
lemma regular_enrich (h : ∀ i, Regular T p R (U i)) : ∀ i, Regular T p R (enrich U i) := by
  rintro ⟨_|k,i⟩
  · exact h i
  exact (h i).space k

lemma act_enrich (L : Law ι r) (U : Column ι) (d : Option Index) (i : ι) (z : Event) :
    act (L.tangent.freeze (enrich U)) (enrich U) (d,i) z =
      act (L.freeze U) (fun j => enrich U (d,j)) i z := by
  simp only [act,Law.freeze,Law.tangent,Law.tangentA,principalLayer,Law.symbol,
    Layer,Fintype.sum_prod_type,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rfl


end Wave
end Vacuum.Repair
