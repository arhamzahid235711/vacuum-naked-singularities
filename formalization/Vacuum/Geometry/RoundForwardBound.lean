module

public import Vacuum.Geometry.RoundForward
import Mathlib.Tactic.Positivity

/-!
Quantitative direction from the measured conormal derivatives to
the compact rotational expressions in the global elliptic bounds.
All constants are independent of the cut and the spacetime fields.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Set MeasureTheory

def slice (u v : ℝ) (G : Vec → ℝ) := ∫ z in disk, G (place u v z)

def onTile (K : Set Vec) (u v : ℝ) := ∀ z ∈ disk, place u v z ∈ K

def sliceReg (n : ℕ) (f : Scalar) (u v : ℝ) := ∀ z, ContDiffAt ℝ n f (place u v z)

def highSum (m : ℝ) (n : ℕ) (f : Scalar) (x : Vec) :=
  angularSum n f x + if m = 0 then 0 else sumSq n f x

variable {m : ℝ} {n k : ℕ} {J : List Slot} {I : List Direction} {u v : ℝ}
    {f : Scalar} {K : Set Vec}

theorem slice_nonneg {G : Vec → ℝ} (h : ∀ x, 0 ≤ G x) :
    0 ≤ slice u v G := setIntegral_nonneg disk_measurable fun _ _ => h _

theorem highSum_nonneg (m : ℝ) (n : ℕ) (f : Scalar) (x : Vec) :
    0 ≤ highSum m n f x := by
  apply add_nonneg (angularSum_nonneg ..)
  split
  · exact le_rfl
  · exact sumSq_nonneg ..

theorem sliceReg.weaken (hf : sliceReg n f u v) (h : k ≤ n) :
    sliceReg k f u v := fun z => (hf z).of_le (Nat.cast_le.mpr h)

theorem sliceReg.sum (hf : sliceReg n f u v) :
    Continuous (sumSq n f ∘ place u v) :=
  continuous_iff_continuousAt.mpr fun z =>
    (sumSq_cont (hf z)).comp (place_regular u v z 1).continuousAt

theorem sliceReg.angular (hf : sliceReg (n+1) f u v) :
    Continuous (angularSum n f ∘ place u v) :=
  (sliceReg.sum (n:=n) (f:=du 2 f) (fun z => du_reg (hf z) 2)).add
    (sliceReg.sum (n:=n) (f:=du 3 f) (fun z => du_reg (hf z) 3))

theorem sliceReg.high (hf : sliceReg (n+1) f u v) (m : ℝ) :
    Continuous (highSum m n f ∘ place u v) := by
  by_cases hm : m = 0
  · simpa [highSum,hm,Function.comp_def] using hf.angular
  · simpa [highSum,hm,Function.comp_def] using hf.angular.fun_add (hf.weaken (Nat.le_succ _)).sum

theorem sliceReg.turns (hf : sliceReg k f u v) (m : ℝ)
    (hi : I.length + J.length ≤ k) :
    Continuous (Round.turns I m (iter J f) ∘ place u v) ∧
    Round.turns I m (iter J f) ∘ place u v = lift I m (cut J f u v) := by
  have h (z : Point) := iter_reg J (hf z) (n:=I.length) hi
  exact ⟨continuous_iff_continuousAt.mpr fun z =>
    (turns_regular I m (n:=0) (h z) (by omega)).continuousAt.comp
      (place_regular u v z 1).continuousAt,turns_cut I m h le_rfl⟩

theorem slice_from_bound {R : Test Scalar} {G : Scalar → Vec → ℝ} {F : Family Scalar}
    {C : ℝ} (ht : onTile K u v) (hh : ∀ z, R f (place u v z))
    (hc : Continuous (F f ∘ place u v)) (hg : Continuous (G f ∘ place u v))
    (hb : ∀ p y, y ∈ K → R p y → normSq (F p y) ≤ C * G p y) :
    patch (F f ∘ place u v) ≤ C * slice u v (G f) := by
  rw [patch,slice,← integral_const_mul]
  refine setIntegral_mono_on (hc.norm.pow 2).integrableOn_Icc
    (hg.integrableOn_Icc.const_mul _) disk_measurable ?_
  intro z hz
  rw [← normSq_eq_norm_sq]
  exact hb f _ (ht z hz) (hh z)

namespace Transfer

theorem to_plain_bound (m : ℝ) (hi : I.length + J.length ≤ n)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v, onTile K u v → sliceReg n f u v →
      patch (lift I m (cut J f u v)) ≤ C * slice u v (sumSq n f) := by
  have ha : ∀ F, plain n F → ∀ f x, normSq (F f x) ≤ sumSq n f x := by
    rintro _ ⟨L,hL,rfl⟩ f x
    exact sumSq_ge hL f x
  obtain ⟨C,hC,hb⟩ := (to_plain m hi).budget hc hk (sumSq_nonneg n) ha
  refine ⟨C,hC,fun f u v ht hf => ?_⟩
  obtain ⟨hd,he⟩ := hf.turns m hi
  rw [← he]
  exact slice_from_bound (R:=finiteTest n) ht hf hd hf.sum hb

theorem to_highest_bound (m : ℝ) (b : Direction) (hi : I.length + J.length ≤ n)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v, onTile K u v → sliceReg (n+1) f u v →
      patch (lie b m (lift I m (cut J f u v))) ≤ C * slice u v (highSum m n f) := by
  have ha : ∀ F, highest m n F → ∀ f x, normSq (F f x) ≤ highSum m n f x := by
    intro F hF f x
    rcases hF with ⟨hm,L,hL,rfl⟩|⟨i,hi,L,hL,rfl⟩
    · rw [highSum,ite_eq_right hm]
      exact (sumSq_ge hL f x).trans (le_add_of_nonneg_left (angularSum_nonneg ..))
    · apply ((sumSq_ge hL _ _).trans (angularSum_ge hi n _ _)).trans
      apply le_add_of_nonneg_right
      split
      · exact le_rfl
      · exact sumSq_nonneg ..
  obtain ⟨C,hC,hb⟩ := (to_highest m b hi).budget hc hk (highSum_nonneg m n) ha
  refine ⟨C,hC,fun f u v ht hf => ?_⟩
  obtain ⟨hd,he⟩ := hf.turns m (I:=b::I) (J:=J) (by simp; omega)
  rw [lift] at he
  rw [← he]
  exact slice_from_bound (R:=Repair.test n) ht hf hd (hf.high m) hb

theorem rotation_bound (m : ℝ) (hi : I.length + J.length ≤ n)
    (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v, onTile K u v → sliceReg (n+1) f u v →
      patchRotation m (lift I m (cut J f u v)) ≤ C * slice u v (highSum m n f) := by
  choose C hC hb using fun i => to_highest_bound m (basis i) hi hc hk
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun f u v ht hf => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hb i f u v ht hf

end Transfer
end Vacuum.Geometry.Spin.Spherical.Round
