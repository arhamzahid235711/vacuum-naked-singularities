module

public import Vacuum.Geometry.AnnularTile

/-!
# Coordinate changes on closed pieces of annular shells

The quantitative compactness classes measure ordinary coordinate words on
closed pieces. Derivatives used in those words are ambient derivatives.
To handle chart boundaries we keep track of equalities on germs when
differentiating, even if the point lies on a face of the closed piece.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Estimate

open Geometry Spin Spherical Calc Filter Set
open scoped Topology

variable {k : ℕ} {S T : Set Vec} {f : ℕ → Vec → ℝ}

theorem glue (h : Ordinary k f S) (g : Ordinary k f T) : Ordinary k f (S ∪ T) := by
  constructor
  · filter_upwards [h.regular,g.regular] with j hj gj x hx
    exact hx.elim (hj x) (gj x)
  intro w hw
  obtain ⟨A,hA,ha⟩ := h.bound w hw
  obtain ⟨B,_,hb⟩ := g.bound w hw
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [ha,hb] with j hj gj x hx
  exact hx.elim (fun h' => le_max_of_le_left (hj x h')) (fun h' => le_max_of_le_right (gj x h'))

theorem fixed {g : Vec → ℝ} (hc : IsCompact S) (h : ∀ x ∈ S, ContDiffAt ℝ k g x) :
    Ordinary k (fun _ => g) S := by
  induction k generalizing g with
  | zero =>
    refine Ordinary.assemble (Eventually.of_forall fun _ => h) ?_ (by simp)
    obtain ⟨A,ha⟩ := hc.exists_bound_of_continuousOn
      (show ContinuousOn g S from fun x hx => (h x hx).continuousAt.continuousWithinAt)
    exact ⟨|A|,abs_nonneg _,Eventually.of_forall fun _ x hx =>
      by simpa [Real.norm_eq_abs] using (ha x hx).trans (le_abs_self A)⟩
  | succ k ih =>
    refine Ordinary.assemble (Eventually.of_forall fun _ => h)
      (ih (fun x hx => (h x hx).of_le (by simp))).value ?_
    rintro m hm i
    obtain rfl := Nat.succ.inj hm
    exact ih fun x hx => D_regular _ (h x hx) (by simp)

theorem sum {I : Type} [Fintype I] {a : I → ℕ → Vec → ℝ} (h : ∀ i, Ordinary k (a i) S) :
    Ordinary k (fun j x => ∑ i, a i j x) S := by
  classical
  suffices ∀ t : Finset I, Ordinary k (fun j x => ∑ i ∈ t, a i j x) S from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using Ordinary.constant (S := S) (k := k) 0
  | insert i t hi ih => simpa only [Finset.sum_insert hi] using! (h i).add ih

theorem expand (v : Vec) (g : Vec → ℝ) (x : Vec) :
    D v g x = ∑ i, v i * D (axis i) g x := by
  change fderiv ℝ g x v = _
  conv_lhs => rw [← vec_expand v]
  simp [map_sum,D]

theorem compose {Φ : Vec → Vec} (hc : IsCompact S) (hf : Ordinary k f T)
    (hr : ∀ x ∈ S, ContDiffAt ℝ k Φ x) (ht : MapsTo Φ S T) :
    Ordinary k (fun j => f j ∘ Φ) S := by
  induction k generalizing f with
  | zero =>
    refine Ordinary.assemble ?_ ?_ (by simp)
    · filter_upwards [hf.regular] with j hj x hx
      exact (hj _ (ht hx)).comp x (hr x hx)
    obtain ⟨A,hA,ha⟩ := hf.value
    exact ⟨A,hA,ha.mono fun _ hj _ hx => hj _ (ht hx)⟩
  | succ k ih =>
    refine Ordinary.assemble ?_
      (ih (hf.lower (Nat.le_succ k)) (fun x hx => (hr x hx).of_le (by simp))).value ?_
    · filter_upwards [hf.regular] with j hj x hx
      exact (hj _ (ht hx)).comp x (hr x hx)
    rintro m hm i
    obtain rfl := Nat.succ.inj hm
    have hc₁ (l : Slot) : Ordinary k (fun _ x => D (axis i) Φ x l) S := by
      apply fixed hc
      intro x hx
      exact contDiffAt_pi.mp (D_regular _ (hr x hx) (m := k) (by simp)) l
    refine (sum fun l => (hc₁ l).mul
      (ih (hf.dir l) fun x hx => (hr _ hx).of_le (by simp))).congr ?_
    filter_upwards [hf.regular] with j hj x hx
    filter_upwards [(hr x hx).eventually (by simp), (hr x hx).continuousAt.eventually
      ((hj _ (ht hx)).eventually (by simp))] with y h₁ h₂
    exact (D_comp _ (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))).trans
      (expand _ _ _)

end Vacuum.Cap.Estimate
