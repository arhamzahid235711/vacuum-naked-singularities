module

public import Vacuum.Geometry.NormalWords
import Mathlib.Tactic.FinCases

/-!
The projected derivative may be taken before the scalar Lie word in
the sense of finite conormal expansions. In particular an extra
ordinary v derivative of P is never needed for m(P_I P).
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter
open scoped Topology

theorem conormal_bracket (i j : Slot) (x : Vec) :
    br (conormal i) (conormal j) x = 0 := by
  have he (k : Slot) (hk : k ≠ 0) : conormal k = fun _ => axis k := by
    funext y
    simp [conormal,hk]
  by_cases hi : i=0 <;> by_cases hj : j=0
  · rw [hi,hj,br,sub_self]
  · rw [hi,he j hj,br,D_const]
    unfold conormal
    simp only [ite_true]
    rw [D_smul _ (coord_diff x 0) (differentiableAt_const _),D_const,D_coord]
    simp [Ne.symm hj]
  · rw [hj,he i hi,br,D_const]
    unfold conormal
    simp only [ite_true]
    rw [D_smul _ (coord_diff x 0) (differentiableAt_const _),D_const,D_coord]
    simp [Ne.symm hi]
  · rw [he i hi,he j hj,br,D_const,D_const,sub_zero]

theorem du_commute (i j : Slot) {x : Vec} {f : Scalar} (hf : ContDiffAt ℝ 2 f x) :
    du i (du j f) x = du j (du i f) x := by
  have he := br_apply hf ((conormal_reg i 1 x).differentiableAt one_ne_zero)
    ((conormal_reg j 1 x).differentiableAt one_ne_zero)
  rw [conormal_bracket] at he
  exact sub_eq_zero.mp (he.trans (map_zero _))

theorem iter_du (i : Slot) (I : List Slot) {x : Vec} {f : Scalar}
    (hf : ContDiffAt ℝ (↑(I.length+1:ℕ)) f x) :
    du i (iter I f) x = iter I (du i f) x := by
  induction I generalizing x with
  | nil => rfl
  | cons j I ih =>
    have hh := iter_reg I hf (n:=2) (by simp; omega)
    rw [Nat.cast_ofNat] at hh
    rw [iter,du_commute i j hh,iter]
    apply D_congr
    filter_upwards [hf.eventually (Inputs.finite _)] with y hy
    exact ih (hy.of_le (Nat.cast_le.mpr (by simp)))

variable {Q : Type*} {A P : Atoms Q} {R S : Test Q} {f : Family Q}

theorem Span.axis_step (i : Slot) (h : Span R A f) (hs : Covers S R)
    (hb : ∀ u, A u → DiffOn S u)
    (hc : ∀ u, A u → Span S P u)
    (hd : ∀ u, A u → Span S P (fun q => du i (u q))) :
    Span S P (fun q => du i (f q)) := by
  induction h with
  | basic h => exact hd _ h
  | zero =>
    apply Span.zero.eq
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

namespace Repair

def projected (n : ℕ) (i : Slot) (f : Family Scalar) : Prop :=
  ∃ J : List Slot, J.length ≤ n ∧ (f = iter J ∨ f = fun P => iter J (du i P))

theorem scalar_projected {n : ℕ} {f : Family Scalar} (h : ScalarBound n f) (i : Slot) :
    Span (test n) (projected n i) (fun P => du i (f P)) := by
  have hc : Covers (test n) (scalar.regular n) := by
    intro P x _ hp
    have hh : ContDiffAt ℝ n P x := hp.of_le (Nat.cast_le.mpr (Nat.le_succ _))
    exact (hh.eventually (Inputs.finite _)).mono fun y hy _ => hy
  apply Span.axis_step i h hc
  · rintro _ ⟨_,J,hJ,rfl⟩ P x _ hp
    simp only [scalar,Nat.sub_zero,weight_zero]
    exact iter_diff J hp (by omega)
  · rintro _ ⟨_,J,hJ,rfl⟩
    exact Span.basic ⟨J,hJ,Or.inl (by simp [scalar,weight_zero])⟩
  · rintro _ ⟨_,J,hJ,rfl⟩
    have he : projected n i (fun P => iter J (du i P)) := ⟨J,hJ,Or.inr rfl⟩
    apply (Span.basic he).eq
    intro P x _ hp
    simp [scalar,weight_zero]
    exact (iter_du i J (hp.of_le (Nat.cast_le.mpr (by omega)))).symm

end Repair
end Vacuum.Geometry.Spin.Spherical.Calc
