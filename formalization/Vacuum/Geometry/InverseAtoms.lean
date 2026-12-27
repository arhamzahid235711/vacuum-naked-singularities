module

public import Vacuum.Geometry.SignedHierarchy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Inverse of the Lie-word filtration. Work only with lifted words from
the chosen seven generators. Each conormal derivative can be replaced
by a lifted word and one spin action of strictly lower order.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Inverse

open Filter Complex
open scoped Topology

abbrev Input := Vec → Pack

def values (J : Index) (Y : Input) := Lie.lifted (words (modes J)) Y

def slot (J : Index) (r : Fin 5) (Y : Input) (x : Vec) := values J Y x r

def test (n : ℕ) (Y : Input) (x : Vec) := ContDiffAt ℝ n Y x

def atoms (n h : ℕ) (f : Family Input) : Prop :=
  ∃ J r, J ∈ through n ∧ f = weight (h-r.val) (slot J r)

abbrev Raw (n h : ℕ) := Span (test n) (atoms n h)

variable {n h k : ℕ} {J : Index} {r : Fin 5} {Y : Input} {x : Vec}

theorem slot_bound (hj : J ∈ through n) (hr : h-r.val ≤ k) :
    Raw n h (weight k (slot J r)) :=
  Span.more_weight (Span.basic (show atoms n h (weight (h-r.val) (slot J r)) from
    ⟨J,r,hj,rfl⟩)) hr

theorem slot_high (hj : J ∈ through n) (hr : h-r.val ≤ k) :
    Raw n h (weight k (fun Y x => next (values J Y x) r)) := by
  fin_cases r
  · exact slot_bound (r:=1) hj (by simp at hr ⊢; omega)
  · exact slot_bound (r:=2) hj (by simp at hr ⊢; omega)
  · exact slot_bound (r:=3) hj (by simp at hr ⊢; omega)
  · exact slot_bound (r:=4) hj (by simp at hr ⊢; omega)
  · exact Span.zero.congr (by simp [weight,next])

theorem slot_low (hj : J ∈ through n) (hr : h-r.val ≤ k) :
    Raw n h (weight (k+1) (fun Y x => prev (values J Y x) r)) := by
  fin_cases r
  · exact Span.zero.congr (by simp [weight,prev])
  · exact slot_bound (r:=0) hj (by simp at hr ⊢; omega)
  · exact slot_bound (r:=1) hj (by simp at hr ⊢; omega)
  · exact slot_bound (r:=2) hj (by simp at hr ⊢; omega)
  · exact slot_bound (r:=3) hj (by simp at hr ⊢; omega)

theorem slot_action (hj : J ∈ through n) (hr : h-r.val ≤ k) (m : Mode) :
    Raw n h (weight k (fun Y x => Lie.action (m.generator.A x) (values J Y x) r)) := by
  have ha := ((slot_bound hj hr).mul (alpha_coeff m)).const_mul (4-2*(r.val:ℂ))
  have hb := ((slot_high hj hr).mul (beta_coeff m)).const_mul (4-(r.val:ℂ))
  have hc := ((slot_low hj hr).mul (leakage_coeff m)).const_mul (r.val:ℂ)
  apply ((ha.add hb).add hc).congr
  intro Y x
  simp only [weight,slot,Lie.action,term,alpha,beta,m.lowering,pow_succ,U]
  ring

theorem values_diff (hj : J ∈ through n) (hx : x ∈ patch) (ht : test (n+1) Y x) :
    DifferentiableAt ℝ (values J Y) x := by
  have hs : ∀ g ∈ words (modes J), Lie.Smooth g (1+(words (modes J)).length-1) x :=
    fun g hg => ((ready (modes J) hx.1).smooth g hg).weaken (by omega)
  have hm := modes_le hj
  have hn : ContDiffAt ℝ (↑(1+(words (modes J)).length:ℕ)) Y x :=
    ht.of_le (Nat.cast_le.mpr (by simp only [words,List.length_map]; omega))
  exact (Lie.lifted_reg (words (modes J)) 1 hs hn).differentiableAt (by simp)

theorem value_step (hv : DifferentiableAt ℝ (values J Y) x)
    (j : Fin 7) (r : Fin 5) :
    D ((basisMode j).vector x) (slot J r Y) x =
      slot (j::J) r Y x - Lie.action ((basisMode j).generator.A x) (values J Y x) r := by
  change _ = (D ((basisMode j).vector x) (values J Y) x r +
    Lie.action ((basisMode j).generator.A x) (values J Y x) r) - _
  rw [add_sub_cancel_right,Lie.D_pi _ hv]
  rfl

theorem decomposition_coeff (i : Slot) (j : Fin 7) :
    coeff (fun x => ↑(decomposition x i j)) :=
  coeff.real fun _ hx => decomposition_regular hx.2.ne' _ i j

end Vacuum.Geometry.Spin.Spherical.Calc.Inverse
