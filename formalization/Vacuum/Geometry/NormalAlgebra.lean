module

public import Vacuum.Geometry.ConormalRows
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Ordinary and conormal derivatives of a scalar. A derivative normal to
the front is kept separate until multiplied by the defining function.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter
open scoped Topology ContDiff

def normal (f : Scalar) : Scalar := D (axis 0) f

def travel (m : Mode) (f : Scalar) (x : Vec) := D (m.vector x) f x

def scalarWord : List Mode → Scalar → Scalar
  | [], f => f
  | m::J, f => travel m (scalarWord J f)

theorem normal_u (f : Scalar) (x : Vec) : U x * normal f x = du 0 f x := by
  simp [normal,U,du,conormal,D,Complex.real_smul]

theorem normal_reg {f : Scalar} {x : Vec} {n k : ℕ} (hf : ContDiffAt ℝ k f x) (hk : n < k) :
    ContDiffAt ℝ n (normal f) x :=
  D_regular _ hf (by exact_mod_cast hk)

theorem scalar_reg (J : List Mode) {f : Scalar} {x : Vec} {n k : ℕ}
    (hx : x ∈ patch) (hf : ContDiffAt ℝ k f x) (hk : n + J.length ≤ k) :
    ContDiffAt ℝ n (scalarWord J f) x := by
  induction J generalizing n with
  | nil => exact hf.of_le (Nat.cast_le.mpr hk)
  | cons m J ih =>
    have hl := ih (n:=n+1) (by simp only [List.length_cons] at hk; omega)
    exact (hl.fderiv_right (by simp)).clm_apply (m.vector_reg hx.1 n)

theorem normal_conormal_bracket (i : Slot) (x : Vec) :
    br (fun _ => axis 0) (conormal i) x = if i=0 then axis 0 else 0 := by
  rw [br,D_const,sub_zero]
  unfold conormal
  by_cases hi : i=0
  · subst i
    simp only [ite_true]
    rw [D_smul _ (coord_diff x 0) (differentiableAt_const _),D_const,D_coord]
    simp
  · simp [hi]

theorem normal_du {f : Scalar} {x : Vec} (hf : ContDiffAt ℝ 2 f x) (i : Slot) :
    normal (du i f) x = du i (normal f) x + if i=0 then normal f x else 0 := by
  have he := br_apply hf (differentiableAt_const (axis 0))
    ((conormal_reg i 1 x).differentiableAt one_ne_zero)
  rw [normal_conormal_bracket] at he
  have hh : D (if i=0 then axis 0 else 0) f x = if i=0 then normal f x else 0 := by
    by_cases hi : i=0 <;> simp [hi,normal,D]
  rw [hh] at he
  exact sub_eq_iff_eq_add'.mp he

variable {Q : Type*} {A P : Atoms Q} {R S : Test Q} {f : Family Q}

theorem Span.normal (h : Span R A f) (hs : Covers S R)
    (hb : ∀ u, A u → DiffOn S u)
    (hc : ∀ u, A u → Span S P u)
    (hd : ∀ u, A u → Span S P (fun q => Calc.normal (u q))) :
    Span S P (fun q => Calc.normal (f q)) := by
  induction h with
  | basic h => exact hd _ h
  | zero =>
    apply zero.eq
    intro q x _ _
    exact (D_const _ _ _).symm
  | add ha hk h k =>
    apply (h.add k).eq
    intro q x hx hr
    exact (D_add _ (ha.diff hs hb q x hx hr) (hk.diff hs hb q x hx hr)).symm
  | @mul a u hca ha h =>
    have hn : coeff (Calc.normal a) := fun x hx => D_regular _ (hca x hx) (by simp)
    apply (((ha.extend hs.admits hc).mul hn).add (h.mul hca)).eq
    intro q x hx hr
    exact (D_product (hca.diff hx) (ha.diff hs hb q x hx hr) _).symm
  | eq _ he h =>
    apply h.eq
    intro q x hx hr
    apply D_congr
    filter_upwards [patch_open.eventually_mem hx,hs q x hx hr] with y hy ht
    exact he _ _ hy ht

def scalar : Inputs Scalar Unit := ⟨fun _ P => P,fun _ => 0⟩

abbrev ScalarBound (n : ℕ) (f : Family Scalar) := Level scalar.scale n 0 f

theorem scalar_bound (J : List Mode) : ScalarBound J.length (scalarWord J) := by
  induction J with
  | nil => exact scalar.original ()
  | cons m J ih => exact Level.move ih m

theorem iter_bound (I : List Slot) {n : ℕ} (hi : I.length ≤ n) : ScalarBound n (iter I) :=
  Span.basic ⟨(),I,hi,by simp [scalar,weight_zero]⟩

end Vacuum.Geometry.Spin.Spherical.Calc
