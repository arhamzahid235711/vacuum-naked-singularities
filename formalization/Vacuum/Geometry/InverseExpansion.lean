module

public import Vacuum.Geometry.InverseAtoms
import Mathlib.Tactic.Ring

/-!
Word-by-word inverse filtration, including derivatives of every
inverse coefficient and every component of the Lorentz action.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Inverse

open Filter Complex
open scoped Topology

variable {n h k : ℕ} {J : Index} {r : Fin 5} {Y : Input} {x : Vec} {f : Family Input}

theorem covers (hk : k ≤ n) : Covers (test n) (test k) :=
  fun _ _ _ ht => (ht.of_le (Nat.cast_le.mpr hk)).eventually (Inputs.finite _)

theorem regular (hf : atoms n h f) : DiffOn (test (n+1)) f := by
  obtain ⟨J,r,hj,rfl⟩ := hf
  have ht : DiffOn (test (n+1)) (slot J r) :=
    fun _ _ hx hy => differentiableAt_pi.mp (values_diff hj hx hy) r
  exact ht.weighted _

theorem persist (hk : k ≤ n) (hf : atoms k h f) : Raw n h f := by
  obtain ⟨J,r,hj,rfl⟩ := hf
  exact Span.basic ⟨J,r,(mem_through _ _).mpr (((mem_through _ _).mp hj).trans hk),rfl⟩

theorem derivative_slot (hj : J ∈ through n) (hr : h-r.val ≤ k) (i : Slot) :
    Raw (n+1) h (weight k (fun Y => du i (slot J r Y))) := by
  have ht := (mem_through n J).mp hj
  have hj' : J ∈ through (n+1) := (mem_through _ _).mpr (ht.trans (by omega))
  have hh (j : Fin 7) : j::J ∈ through (n+1) :=
    (mem_through _ _).mpr (Nat.succ_le_succ ht)
  have hb (j : Fin 7) :=
    ((slot_bound (hh j) hr).sub (slot_action hj' hr (basisMode j))).mul
      (decomposition_coeff i j)
  apply (Span.sum Finset.univ hb).eq
  intro Y x hx hy
  have hv := values_diff hj hx hy
  simp only [weight,du,generate hx.2.ne',Complex.real_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [value_step hv]
  ring

theorem derivative (hf : atoms n h f) (i : Slot) : Raw (n+1) h (fun Y => du i (f Y)) := by
  obtain ⟨J,r,hj,rfl⟩ := hf
  have ha := persist (Nat.le_succ n) (h:=h)
    (f:=weight (h-r.val) (slot J r)) ⟨J,r,hj,rfl⟩
  have hb := ha.const_mul (if i=0 then ((h-r.val:ℕ):ℂ) else 0)
  apply (hb.add (derivative_slot hj (r:=r) (h:=h) le_rfl i)).eq
  intro Y x hx hy
  exact (du_weight hx (differentiableAt_pi.mp (values_diff hj hx hy) r) _ _).symm

theorem step (hf : Raw n h f) (i : Slot) : Raw (n+1) h (fun Y => du i (f Y)) :=
  Span.derivative hf (covers (Nat.le_succ n)) (fun _ => regular)
    (fun _ => persist (Nat.le_succ n)) (fun _ => derivative) i

theorem filtration (I : List Slot) (r : Fin 5) :
    Raw I.length r.val (fun Y => iter I (fun x => Y x r)) := by
  induction I with
  | nil =>
    have ht : Raw 0 r.val (weight (r.val-r.val) (slot [] r)) :=
      Span.basic ⟨[],r,by simp [through],rfl⟩
    rw [Nat.sub_self,weight_zero] at ht
    exact ht
  | cons i I ih => exact step ih i

theorem filtration_le (r : Fin 5) {I : List Slot} (hi : I.length ≤ n) :
    Raw n r.val (fun Y => iter I (fun x => Y x r)) :=
  Span.extend (filtration I r) (covers hi).admits (fun _ => persist hi)

end Vacuum.Geometry.Spin.Spherical.Calc.Inverse
