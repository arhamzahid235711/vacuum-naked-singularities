module

public import Vacuum.Geometry.ConormalCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Uniform finite expansions over smooth coefficients. The test and
family parameters ensure all coefficients are independent of the input
fields and of the regularization index. Equality is required only on
the open patch at points where the specified differentiability holds.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set
open scoped Topology

abbrev Family (Q : Type*) := Q → Scalar
abbrev Test (Q : Type*) := Q → Vec → Prop
abbrev Atoms (Q : Type*) := Family Q → Prop

variable {Q B : Type*}

inductive Span (R : Test Q) (A : Atoms Q) : Family Q → Prop
  | basic {f} : A f → Span R A f
  | zero : Span R A (fun _ _ => 0)
  | add {f g} : Span R A f → Span R A g → Span R A (fun q x => f q x + g q x)
  | mul {a f} : coeff a → Span R A f → Span R A (fun q x => a x * f q x)
  | eq {f g} : Span R A f → (∀ q x, x ∈ patch → R q x → f q x = g q x) → Span R A g

def Admits (S R : Test Q) := ∀ q x, x ∈ patch → S q x → R q x

def Covers (S R : Test Q) := ∀ q x, x ∈ patch → S q x → ∀ᶠ y in 𝓝 x, R q y

def DiffOn (R : Test Q) (f : Family Q) :=
  ∀ q x, x ∈ patch → R q x → DifferentiableAt ℝ (f q) x

variable {R S T : Test Q} {A P L : Atoms Q} {f g : Family Q} {a : Scalar}

theorem Covers.admits (h : Covers S R) : Admits S R :=
  fun q x hx hs => (h q x hx hs).self_of_nhds

theorem Admits.refl (R : Test Q) : Admits R R := fun _ _ _ h => h

namespace Span

theorem congr (h : Span R A f) (he : ∀ q x, f q x = g q x) : Span R A g :=
  h.eq (fun q x _ _ => he q x)

theorem neg (h : Span R A f) : Span R A (fun q x => -f q x) :=
  (h.mul (coeff.constant (-1))).congr (by simp)

theorem sub (h : Span R A f) (k : Span R A g) :
    Span R A (fun q x => f q x - g q x) :=
  (h.add k.neg).congr (fun _ _ => (sub_eq_add_neg ..).symm)

theorem mul_right (h : Span R A f) (ha : coeff a) :
    Span R A (fun q x => f q x * a x) :=
  (h.mul ha).congr (fun _ _ => mul_comm ..)

theorem const_mul (h : Span R A f) (c : ℂ) :
    Span R A (fun q x => c * f q x) := h.mul (coeff.constant c)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Family Q}
    (h : ∀ i, Span R A (F i)) :
    Span R A (fun q x => ∑ i ∈ s, F i q x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (R:=R) (A:=A))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem bind {R' : Test B} {P' : Atoms B} (h : Span R A f) (q : B → Q)
    (hs : ∀ b x, x ∈ patch → R' b x → R (q b) x)
    (hb : ∀ u, A u → Span R' P' (fun b => u (q b))) :
    Span R' P' (fun b => f (q b)) := by
  induction h with
  | basic h => exact hb _ h
  | zero => exact zero
  | add _ _ h k => exact h.add k
  | mul h _ k => exact k.mul h
  | eq _ he h => exact h.eq (fun b x hx hr => he _ _ hx (hs b x hx hr))

theorem extend (h : Span R A f) (hs : Admits S R) (hb : ∀ u, A u → Span S P u) :
    Span S P f := h.bind id hs hb

theorem widen (h : Span R A f) (hb : ∀ u, A u → Span R P u) :
    Span R P f := h.extend (Admits.refl R) hb

theorem restrict (h : Span R A f) (hs : Admits S R) : Span S A f :=
  h.extend hs (fun _ h => basic h)

theorem diff (h : Span R A f) (hs : Covers S R)
    (hb : ∀ u, A u → DiffOn S u) : DiffOn S f := by
  induction h with
  | basic h => exact hb _ h
  | zero => exact fun _ _ _ _ => differentiableAt_const _
  | add _ _ h k => exact fun q x hx hr => (h q x hx hr).fun_add (k q x hx hr)
  | mul ha _ h => exact fun q x hx hr => (ha.diff hx).fun_mul (h q x hx hr)
  | eq _ he h =>
    intro q x hx hr
    apply (h q x hx hr).congr_of_eventuallyEq
    filter_upwards [patch_open.eventually_mem hx,hs q x hx hr] with y hy ht
    exact (he _ _ hy ht).symm

theorem derivative (h : Span R A f) (hs : Covers S R)
    (hb : ∀ u, A u → DiffOn S u)
    (hc : ∀ u, A u → Span S P u)
    (hd : ∀ u, A u → ∀ i, Span S P (fun q => du i (u q))) (i : Slot) :
    Span S P (fun q => du i (f q)) := by
  induction h with
  | basic h => exact hd _ h i
  | zero =>
    apply zero.eq
    intro q x _ _
    exact (D_const _ _ _).symm
  | add ha hk h k =>
    apply (h.add k).eq
    intro q x hx hr
    exact (D_add _ (ha.diff hs hb q x hx hr) (hk.diff hs hb q x hx hr)).symm
  | mul hca ha h =>
    apply (((ha.extend hs.admits hc).mul (hca.derivative i)).add (h.mul hca)).eq
    intro q x hx hr
    exact (D_product (hca.diff hx) (ha.diff hs hb q x hx hr) _).symm
  | eq _ he h =>
    apply h.eq
    intro q x hx hr
    apply D_congr
    filter_upwards [patch_open.eventually_mem hx,hs q x hx hr] with y hy ht
    exact he _ _ hy ht

theorem move (h : Span R A f) (hs : Covers S R)
    (hb : ∀ u, A u → DiffOn S u)
    (hc : ∀ u, A u → Span S P u)
    (hd : ∀ u, A u → ∀ i, Span S P (fun q => du i (u q))) (m : Mode) :
    Span S P (fun q x => D (m.vector x) (f q) x) := by
  have ha (i : Slot) := (h.derivative hs hb hc hd i).mul (vectorCoeff_smooth m i)
  exact (Span.sum Finset.univ ha).congr fun q x => (D_vector m (f q) x).symm

theorem product (h : Span R A f) (k : Span R P g)
    (hb : ∀ a b, A a → P b → Span R L (fun q x => a q x * b q x)) :
    Span R L (fun q x => f q x * g q x) := by
  induction h with
  | @basic u hu =>
    induction k with
    | basic h => exact hb _ _ hu h
    | zero => exact zero.congr (by simp)
    | add _ _ h k => exact (h.add k).congr fun _ _ => (mul_add ..).symm
    | mul hc _ h => exact (h.mul hc).congr fun _ _ => mul_left_comm ..
    | eq _ he h => exact h.eq (fun q x hx hr => congrArg (_ * ·) (he q x hx hr))
  | zero => exact zero.congr (by simp)
  | add _ _ h k => exact (h.add k).congr fun _ _ => (add_mul ..).symm
  | mul hc _ h => exact (h.mul hc).congr fun _ _ => (mul_assoc ..).symm
  | eq _ he h => exact h.eq (fun q x hx hr => congrArg (· * _) (he q x hx hr))

end Span
end Vacuum.Geometry.Spin.Spherical.Calc
