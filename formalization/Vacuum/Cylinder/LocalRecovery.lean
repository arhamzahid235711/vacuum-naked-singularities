module

public import Vacuum.Cylinder.ExactCoordinates

/-!
# Recovery of the prescribed variable-coefficient equation
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Cylinder
open Repair Repair.Wave Metric
open scoped ContDiff

namespace System

variable {ι : Type} [Fintype ι] {p d : Event} {ℓ a r t T : ℝ} {m : ℕ}
  {S : System ι} {H : S.valid p r} {U : Wave.Field ι} {x : Space}

def atEvent (p d : Event) (ℓ t : ℝ) (x : Space) := p + (d.1 + ℓ*t,d.2 + ℓ • x)

def read (a : ℝ) (V : Wave.Field (Bundle ι)) : Wave.Field ι := fun i => a • V (.inl i)

def unitRhs (S : System ι) (z : Event) (ℓ : ℝ) (W : Wave.Field ι) (i : ι) (x : Space) :=
  (∑ j, ∑ k, S.A k i j (z,atPoint W x) * diff k (W j) x) +
    ℓ * S.source z (atPoint W x) i

theorem actual_law {V : Wave.Field (Bundle ι)} {q : Event}
    (hV : Slice 4 V) (h₁ : lift p (atPoint V x) = (q,atPoint (read a V) x))
    (h₂ : step (atPoint V x) = ℓ) (i : ι) :
    a * H.law.system V (.inl i) x = S.unitRhs q ℓ (read a V) i x := by
  have hd (j : ι) (k) : diff k (read a V j) = a • diff k (V (.inl j)) :=
    diff_smul ((hV.smooth _).differentiable (by simp)) a k
  unfold Law.system
  change a * ((∑ j : Bundle ι, ∑ k, S.principal p k (.inl i) j (atPoint V x) *
    diff k (V j) x) + S.forcing p (.inl i) (atPoint V x)) = _
  rw [Fintype.sum_sum_type]
  simp only [zero_mul,Finset.sum_const_zero,add_zero,principal,forcing,h₁,h₂,
    unitRhs,hd,Pi.smul_apply,smul_eq_mul,source,mul_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [mul_left_comm,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  rfl

variable (P : Starts H m U d ℓ a T)
include P

theorem coordinate_value (hx : ‖x‖ ≤ 2) (ht : |t| < T) :
    let V := trajectory H U d ℓ a T t
    lift p (atPoint V x) = (atEvent p d ℓ t x,atPoint (read a V) x) := by
  let V := trajectory H U d ℓ a T t
  have h₁ : time (atPoint V x) = d.1 + ℓ*t := mark_value P hx ht (.inr none)
  have h₂ : position (atPoint V x) = d.2 + ℓ • x :=
    PiLp.ext fun i => mark_value P hx ht (.inr (some i))
  have h₃ : factor (atPoint V x) = a := mark_value P hx ht (.inl true)
  change lift p (atPoint V x) = _
  rw [lift,h₁,h₂]
  congr 1
  ext j
  rw [actual,h₃]
  rfl

theorem unit_equation (hx : ‖x‖ ≤ 2) (ht : |t| < T) (i : ι) :
    let W := fun u => read a (trajectory H U d ℓ a T u)
    HasDerivAt (fun s => W s i x) (S.unitRhs (atEvent p d ℓ t x) ℓ (W t) i x) t := by
  have hd := (P.interior ht (.inl i) (x := x) (by linarith)).const_mul a
  have he := actual_law (H := H) (P.profile_slice ht.le) (coordinate_value P hx ht)
    (step_value P hx ht) i
  rw [he] at hd
  exact hd

end System
end Vacuum.Cylinder
