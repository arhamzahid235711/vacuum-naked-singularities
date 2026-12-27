module

public import Vacuum.Global.CurrentSign
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Local box with zero boundary current

The divergence theorem is applied on a closed coordinate box. A continuous
nonpositive divergence of integral zero vanishes on the whole interior.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Vacuum.Global.Restart
open Geometry

variable {a b : Vec} {P : Vec → Vec}

def Faces (a b : Vec) (P : Vec → Vec) : Prop :=
  ∀ x ∈ Icc a b, ∀ i, x i = a i ∨ x i = b i → P x = 0

theorem on_face (hb : Faces a b P) (i : Fin 4) (t : ℝ) (ht : t = a i ∨ t = b i)
    (hle : a ≤ b) (x : Fin 3 → ℝ)
    (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    P (i.insertNth (α := fun _ => ℝ) t x) = 0 := by
  have h (j : Fin 4) : i.insertNth (α := fun _ => ℝ) t x j ∈ Icc (a j) (b j) := by
    rcases eq_or_ne i j with rfl | hij
    · rw [Fin.insertNth_apply_same]
      rcases ht with rfl | rfl
      · exact left_mem_Icc.mpr (hle _)
      · exact right_mem_Icc.mpr (hle _)
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    rw [Fin.insertNth_apply_succAbove]
    exact ⟨hx.1 k,hx.2 k⟩
  exact hb _ ⟨fun j => (h j).1,fun j => (h j).2⟩ i (by rw [Fin.insertNth_apply_same]; exact ht)

theorem box_integral_zero (hle : a ≤ b) (hb : Faces a b P)
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 P x) :
    ∫ x in Icc a b, divergence P x = 0 := by
  have hc : ContinuousOn P (Icc a b) := fun _ hx => (h _ hx).continuousAt.continuousWithinAt
  have hd (x) (hx : x ∈ (univ.pi fun i => Ioo (a i) (b i)) \ (∅ : Set Vec)) :
      HasFDerivAt P (fderiv ℝ P x) x :=
    ((h _ ⟨fun i => (hx.1 i trivial).1.le,fun i => (hx.1 i trivial).2.le⟩).differentiableAt
      one_ne_zero).hasFDerivAt
  have hi : IntegrableOn (divergence P) (Icc a b) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc
      fun _ hx => (divergence_cont (h _ hx)).continuousWithinAt
  refine (integral_divergence_of_hasFDerivAt_off_countable (n := 3) a b hle P
    (fderiv ℝ P) ∅ countable_empty hc hd hi).trans ?_
  apply Finset.sum_eq_zero
  intro i _
  have he (t : ℝ) (ht : t = a i ∨ t = b i) :
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        P (i.insertNth (α := fun _ => ℝ) t x) i = 0 := by
    refine (setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Icc ?_).trans (by simp)
    intro x hx
    simp [on_face hb i t ht hle x hx]
  rw [he _ (.inr rfl),he _ (.inl rfl),sub_zero]

theorem box_zero (hle : a ≤ b) (hb : Faces a b P)
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 P x)
    (hs : ∀ x ∈ Icc a b, divergence P x ≤ 0) :
    ∀ x ∈ interior (Icc a b), divergence P x = 0 := by
  have hc : ContinuousOn (divergence P) (Icc a b) :=
    fun _ hx => (divergence_cont (h _ hx)).continuousWithinAt
  have hi : IntegrableOn (divergence P) (Icc a b) volume := hc.integrableOn_compact isCompact_Icc
  have hsign : 0 ≤ᵐ[volume.restrict (Icc a b)] -divergence P :=
    (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx => neg_nonneg.mpr (hs x hx))
  have ha := (setIntegral_eq_zero_iff_of_nonneg_ae hsign hi.neg).mp
    (by simp only [Pi.neg_apply,integral_neg,box_integral_zero hle hb h,neg_zero])
  have he := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset interior_subset ha) isOpen_interior
    (hc.neg.mono interior_subset) continuousOn_const
  intro x hx
  exact neg_eq_zero.mp (he hx)

end Vacuum.Global.Restart
