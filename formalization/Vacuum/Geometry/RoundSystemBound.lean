module

public import Vacuum.Geometry.RoundSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Rotational estimates with a right side expressed solely by ordinary
conormal derivatives. For the shear estimate only derivatives of the
scalar are seen. For the scalar estimate the shear itself occurs as
well, since its rotation contains a zeroth-order spin term.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set Transfer

def spin (p : Bool) : ℝ := if p then 2 else 0

def target (p : Bool) (A : System) := if p then A.shear else A.scalar

def bill (p : Bool) (n : ℕ) (A B : System) (u v : ℝ) :=
  slice u v (highSum (spin (!p)) n (target (!p) A)) +
  slice u v (highSum (spin (!p)) n (target (!p) B)) +
  slice u v (sumSq n A.rhs) + slice u v (sumSq n B.rhs)

variable {A B : System} {n : ℕ} {u v : ℝ} {J : List Slot} {I : List Direction}
    {K : Set Vec}

theorem System.Valid.target_reg (h : A.Valid n u v) (p : Bool) :
    sliceReg (n+1) (target p A) u v := by
  cases p
  · exact h.trace.weaken (by omega)
  · exact h.shape.weaken (by omega)

theorem patchRotation_nonneg (m : ℝ) (f : Section) : 0 ≤ patchRotation m f :=
  Finset.sum_nonneg fun _ _ => patch_nonneg _

theorem Pair.rotated (h : Pair A B n u v) (p : Bool) (ht : temporal J)
    (hi : I.length + J.length ≤ n) :
    patchRotation (spin p) (lift I (spin p) (cut J (target p A) u v)) ≤
      36*(patchRotation (spin (!p)) (lift I (spin (!p)) (cut J (target (!p) A) u v)) +
        patchRotation (spin (!p))
          (lift (I.map opposite) (spin (!p)) (cut J (target (!p) B) u v)) +
        patch (lift I 1 (cut J A.rhs u v)) +
        patch (lift (I.map opposite) 1 (cut J B.rhs u v))) := by
  have he := h.overlaps ht (by omega)
  have ht' : I.length+2+J.length ≤ n+2 := by omega
  have hh := compact_relation he.1 he.2
    (fun z => (iter_reg J (h.first.shape z) ht').comp z (place_regular u v z _))
    (fun z => (iter_reg J (h.second.shape z) ht').comp z (place_regular u v z _))
    (fun z => (iter_reg J (h.first.trace z) ht').comp z (place_regular u v z _))
    (fun z => (iter_reg J (h.second.trace z) ht').comp z (place_regular u v z _))
    (h.first.commutes ht (by omega)) (h.second.commutes ht (by omega)) (le_refl I.length)
  cases p
  · refine hh.2.trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)
    exact add_nonneg (add_nonneg (add_nonneg (patchRotation_nonneg ..)
      (patchRotation_nonneg ..)) (patch_nonneg _)) (patch_nonneg _)
  · exact hh.1

theorem four_terms {a b c d e f g h A B C D : ℝ}
    (ha : a ≤ A*e) (hb : b ≤ B*f) (hc : c ≤ C*g) (hd : d ≤ D*h)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    a+b+c+d ≤ max (max A B) (max C D)*(e+f+g+h) := by
  rw [mul_add,mul_add,mul_add]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact ha.trans (mul_le_mul_of_nonneg_right
      ((le_max_left A B).trans (le_max_left _ _)) he)
  · exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_right A B).trans (le_max_left _ _)) hf)
  · exact hc.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C D).trans (le_max_right _ _)) hg)
  · exact hd.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C D).trans (le_max_right _ _)) hh)

def comparison (p : Bool) (n : ℕ) : Claim := fun f u v d =>
  ∃ A B, Pair A B n u v ∧ f = target p A ∧ d = bill p n A B u v

theorem rotation_comparison (p : Bool) (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    RotationBound (spin p) n K (comparison p n) := by
  intro I J ht hi
  have hl : (I.map opposite).length + J.length ≤ n := by simpa using hi
  obtain ⟨R,hR,hr⟩ := rotation_bound (spin (!p)) hi hc hk
  obtain ⟨S,hS,hs⟩ := rotation_bound (spin (!p)) hl hc hk
  obtain ⟨T,hT,hq⟩ := to_plain_bound 1 hi hc hk
  obtain ⟨U,hU,hu⟩ := to_plain_bound 1 hl hc hk
  refine ⟨36*max (max R S) (max T U),by positivity,?_⟩
  rintro _ u v _ hK _ ⟨A,B,h,rfl,rfl⟩
  apply (h.rotated p ht hi).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact four_terms (hr _ _ _ hK (h.first.target_reg _)) (hs _ _ _ hK (h.second.target_reg _))
    (hq A.rhs _ _ hK (h.first.regular.weaken (Nat.le_succ _)))
    (hu B.rhs _ _ hK (h.second.regular.weaken (Nat.le_succ _)))
    (slice_nonneg (highSum_nonneg _ _ _)) (slice_nonneg (highSum_nonneg _ _ _))
    (slice_nonneg (sumSq_nonneg _ _)) (slice_nonneg (sumSq_nonneg _ _))

theorem conormal_comparison (p : Bool) (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B u v, onTile K u v → Pair A B n u v →
      slice u v (angularSum n (target p A)) ≤ C * bill p n A B u v := by
  obtain ⟨C,hC,hb⟩ := (rotation_comparison p n hc hk).inverse hc hk
  exact ⟨C,hC,fun A B _ _ ht h => hb _ _ _ _ ht (h.first.target_reg p) ⟨A,B,h,rfl,rfl⟩⟩

end Vacuum.Geometry.Spin.Spherical.Round
