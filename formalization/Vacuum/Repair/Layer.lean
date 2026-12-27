module

public import Vacuum.Repair.Uniqueness

/-!
# One layer of spatial differentiation on an enlarged state space
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

abbrev Layer (ι : Type*) := Option Index × ι

def layerPart {ι : Type*} (y : State (Layer ι)) (d : Option Index) : State ι :=
  fun i => y (d,i)

def principalLayer {ι : Type*} (A : Principal ι) : Principal (Layer ι) :=
  fun k i j => if i.1 = j.1 then A k i.2 j.2 else 0

def up {ι : Type*} (f : State ι → ℝ) : State (Layer ι) → ℝ :=
  fun y => f (layerPart y none)

def read {ι : Type*} (i : ι) (u : State ι) := u i

def differentiate {ι : Type*} [Fintype ι] (f : State ι → ℝ) (k : Index)
    (u : State (Layer ι)) : ℝ :=
  ∑ i, up (componentD f i) u * u (some k,i)

variable {ι : Type*} [Fintype ι] {r : ℝ} {f g : State ι → ℝ}

lemma part_norm (y : State (Layer ι)) (d : Option Index) :
    ‖layerPart y d‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => norm_le_pi_norm y (d,i)

lemma part_smooth (ι : Type*) [Fintype ι] (d : Option Index) :
    ContDiff ℝ ∞ (fun y : State (Layer ι) => layerPart y d) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ => ℝ) (d,i)

namespace Coeff

lemma add (h : Coeff r f) (k : Coeff r g) : Coeff r (f+g) :=
  ⟨fun _ hu => (h.smooth _ hu).add (k.smooth _ hu)⟩

lemma sub (h : Coeff r f) (k : Coeff r g) : Coeff r (f-g) :=
  ⟨fun _ hu => (h.smooth _ hu).sub (k.smooth _ hu)⟩

lemma mul (h : Coeff r f) (k : Coeff r g) : Coeff r (f*g) :=
  ⟨fun _ hu => (h.smooth _ hu).mul (k.smooth _ hu)⟩

lemma sum {κ : Type*} [Fintype κ] (F : κ → State ι → ℝ) (h : ∀ i, Coeff r (F i)) :
    Coeff r (fun u => ∑ i, F i u) :=
  ⟨fun _ hu => ContDiffAt.sum (s := Finset.univ) (fun i _ => (h i).smooth _ hu)⟩

lemma const (r c : ℝ) : Coeff (ι := ι) r (fun _ => c) := ⟨fun _ _ => contDiffAt_const⟩

lemma read (r : ℝ) (i : ι) : Coeff r (Wave.read i) :=
  ⟨fun _ _ => (contDiff_apply ℝ (fun _ => ℝ) i).contDiffAt⟩

lemma up (h : Coeff r f) : Coeff r (Wave.up f) :=
  ⟨fun u hu => (h.smooth _ ((part_norm u none).trans hu)).comp (f:=fun y : State (Layer ι) => layerPart y none) u
    (part_smooth ι none).contDiffAt⟩

lemma differentiate (h : Coeff r f) (k : Index) : Coeff r (Wave.differentiate f k) :=
  Coeff.sum (fun i => Wave.up (componentD f i) * Wave.read (some k,i))
    (fun i => (h.derivative i).up.mul (Coeff.read ..))

end Coeff

lemma differentiate_zero (f : State ι → ℝ) (k : Index) : differentiate f k 0 = 0 := by
  simp [differentiate]

lemma layer_total (u : State (Layer ι)) : total u = ∑ d, total (layerPart u d) := by
  simp [total,layerPart,Layer,Fintype.sum_prod_type]

lemma layer_moment (A : Principal ι) (u : State (Layer ι)) (k : Index) :
    moment (principalLayer A) k u = ∑ d, moment A k (layerPart u d) := by
  simp [moment,principalLayer,layerPart,Layer,Fintype.sum_prod_type,ite_mul,
    Finset.sum_ite_irrel]

lemma Signal.layer {c : ℝ} {A : Principal ι} (h : Signal c A) :
    Signal c (principalLayer A) := by
  intro y u
  simp_rw [layer_moment,layer_total,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun d _ => h y (layerPart u d))


end Wave
end Vacuum.Repair
