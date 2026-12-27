module

public import Vacuum.Geometry.FrontSeam
public import Vacuum.Geometry.RoundInverseBound
import Mathlib.Tactic.FinCases

/-! Inversion of pure angular normal forms at a fixed affine clock.
There is no time word in the right hand side, even at the top order. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Span

open Filter
open scoped Topology

theorem one_derivative {α : Type*} {R S : Test α} {A P : Atoms α}
    {f : Family α} (h : Span R A f) (hs : Covers S R)
    (hb : ∀ u, A u → DiffOn S u)
    (hc : ∀ u, A u → Span S P u) (i : Slot)
    (hd : ∀ u, A u → Span S P (fun q => du i (u q))) :
    Span S P (fun q => du i (f q)) := by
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

end Vacuum.Geometry.Spin.Spherical.Calc.Span

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology

def pureAtom (m : ℝ) (n : ℕ) (F : Family Scalar) :=
  ∃ I : List Direction, I.length ≤ n ∧ F = turns I m

abbrev Pure (m : ℝ) (n : ℕ) := Span (Repair.test n) (pureAtom m n)

variable {m : ℝ} {n k : ℕ} {F : Family Scalar} {f : Scalar} {i : Slot} {I : List Slot}
    {K : Set Vec} {u v : ℝ} {P : Transfer.Claim}

theorem pure_weaken (h : pureAtom m n F) (hk : n ≤ k) : pureAtom m k F := by
  rcases h with ⟨J,hJ,rfl⟩
  exact ⟨J,hJ.trans hk,rfl⟩

theorem pure_reg (h : pureAtom m n F) : DiffOn (Repair.test (n+1)) F := by
  rcases h with ⟨J,hJ,rfl⟩
  intro f x _ hf
  unfold Repair.test at hf
  exact (turns_regular J m (n:=1) hf (by omega)).differentiableAt (by simp)

theorem pure_deriv (h : Pure m n F) (hi : Horizontal i) :
    Pure m (n+1) (fun f => du i (F f)) := by
  apply h.one_derivative (Repair.scale.covers n) (fun _ => pure_reg)
    (fun _ h => Span.basic (pure_weaken h (Nat.le_succ _))) i
  rintro _ ⟨J,hJ,rfl⟩
  apply Transfer.horizontal (m:=m) _ hi
  exact fun j => Span.basic ⟨basis j::J,by simp [hJ],rfl⟩

theorem pure_word (m : ℝ) (hw : I ∈ cutWords n) : Pure m n (iter I) := by
  obtain ⟨hl,h₀,h₁⟩ := cutWords_mem hw
  have he : Pure m I.length (iter I) := by
    clear hw hl
    induction I with
    | nil => exact Span.basic ⟨[],le_rfl,rfl⟩
    | cons i I ih =>
      simp only [List.mem_cons,not_or] at h₀ h₁
      have hi : Horizontal i := by fin_cases i <;> simp_all [Horizontal]
      exact pure_deriv (ih h₀.2 h₁.2) hi
  apply he.extend
  · intro f x _ hx
    unfold Repair.test at *
    exact hx.of_le (Nat.cast_le.mpr (by omega))
  · exact fun _ ha => Span.basic (pure_weaken ha hl)

theorem slice_cutSq (hf : sliceReg n f u v) :
    slice u v (cutSq n f) = ∑ I ∈ cutWords n, patch (cut I f u v) := by
  have he (I : List Slot) (hi : I ∈ cutWords n) :
      Integrable (fun z => normSq (iter I f (place u v z))) (volume.restrict disk) := by
    have hc : Continuous (cut I f u v) :=
      continuous_iff_continuousAt.mpr fun z =>
        (iter_reg I (hf z) (n:=0) (by simpa using (cutWords_mem hi).1)).continuousAt.comp
          (place_regular u v z 1).continuousAt
    exact (continuous_normSq.comp hc).integrableOn_Icc
  rw [slice]
  unfold cutSq
  rw [integral_finsetSum (cutWords n) he]
  simp only [patch,cut,Function.comp_apply,normSq_eq_norm_sq]

theorem inverse (m : ℝ) (hc : IsCompact K) (hk : K ⊆ Calc.patch)
    (h : ∀ J : List Direction, J.length ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v d,
      onTile K u v → sliceReg (n+1) f u v → P f u v d →
      slice u v (plain (turns J m f)) ≤ C*d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f u v d, onTile K u v → sliceReg (n+1) f u v → P f u v d →
      slice u v (cutSq n f) ≤ C*d := by
  have ha : ∀ G, pureAtom m n G → Transfer.Measured n K P G := by
    rintro _ ⟨J,hJ,rfl⟩
    obtain ⟨C,hC,hb⟩ := h J hJ
    refine ⟨C,hC,fun f u v d ht hf hp => ⟨?_,?_⟩⟩
    · exact fun y _ => ((turns_regular J m (n:=0) (hf y) (by omega)).continuousAt.comp
        (place_regular u v y 1).continuousAt).continuousWithinAt
    · simpa only [patch,Function.comp_apply,slice,plain,normSq_eq_norm_sq]
        using hb _ _ _ _ ht hf hp
  have he (I : List Slot) (hi : I ∈ cutWords n) :=
    Transfer.span_measured hc hk (pure_word m hi) ha
  unfold Transfer.Measured at he
  choose C hC hb using he
  refine ⟨∑ I ∈ (cutWords n).attach, C I.val I.property,Finset.sum_nonneg fun I _ =>
    hC I.val I.property,fun f u v d ht hf hp => ?_⟩
  rw [slice_cutSq (hf.weaken (Nat.le_succ _)),← Finset.sum_attach (cutWords n),Finset.sum_mul]
  exact Finset.sum_le_sum fun I _ => (hb I.val I.property f u v d ht hf hp).2

end Vacuum.Geometry.Spin.Spherical.Round.Front
