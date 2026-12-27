module

public import Vacuum.Fixed.GeometricOperators
public import Vacuum.Fixed.CapSolutions
import Mathlib.Tactic.Ring

/-!
# Continuity of the scalar geometry at the order of the compact ball

A joint continuous logarithm and a uniform high-order bound suffice.
The argument also applies to any scalar field with this modal bound.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal

variable {X : Type*} [PseudoMetricSpace X] {S : Set X} {m : ℕ} {b : ℝ}
    {f : X → ℝ → ℝ}

theorem Represents.lower_order {c : Coeff} {g : ℝ → ℝ} (h : Represents (m+1) c g) :
    Represents m (lower 0 c) g := by
  intro i
  rw [← h i,unweight_apply,unweight_apply,lower_apply,Nat.add_zero,pow_succ,mul_inv_rev]
  ring

theorem scalar_continuous (hs : IsCompact S)
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (S ×ˢ heights))
    (hb : ∀ x ∈ S, ∃ c, Represents (m+1) c (f x) ∧ ‖c‖ ≤ b) :
    ∃ c : X → Coeff, ContinuousOn c S ∧ ∀ x ∈ S, Represents m (c x) (f x) := by
  classical
  let C : X → Coeff := fun x => if h : x ∈ S then (hb x h).choose else 0
  have hc (x) (hx : x ∈ S) : Represents (m+1) (C x) (f x) ∧ ‖C x‖ ≤ b := by
    rw [show C x = _ from dite_eq_left hx]
    exact (hb x hx).choose_spec
  refine ⟨fun x => lower 0 (C x),?_,fun x hx => (hc x hx).1.lower_order⟩
  intro x hx
  apply lower_tendsto (f := C) 0 (eventually_mem_nhdsWithin.mono fun _ hy => (hc _ hy).2)
  intro i
  rw [(hc x hx).1.coordinate i]
  apply (((compact_moment hs hf (2*i) _ hx).tendsto).const_mul (freq i^(m+1))).congr'
  exact eventually_mem_nhdsWithin.mono (fun _ hy => ((hc _ hy).1.coordinate i).symm)

end Vacuum.Fixed.Zonal
