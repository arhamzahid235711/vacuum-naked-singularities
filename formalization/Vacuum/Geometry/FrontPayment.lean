module

public import Vacuum.Geometry.FrontDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recovery of the top W₃ and W₄ front amounts from the actual
signed Gauss boundary. Normal derivatives are absent from this
coercivity argument. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell
open scoped Topology

variable {M N : Lorentz} {E F : Tetrad} {a b e B : ℝ} {n : ℕ}
  {x : Vec}

def normalFlux (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) :=
  ∫ w in wide, faceValue n C M E (sloped 0) (atRatio 0 w)

def normalMass (n : ℕ) (M : Lorentz) (E : Tetrad) :=
  Front.amount n (fun x => W M E x 3) + Front.amount n (fun x => W M E x 4)

theorem normalMass_nonneg (n : ℕ) (M : Lorentz) (E : Tetrad) :
    0 ≤ normalMass n M E :=
  add_nonneg (Front.amount_nonneg ..) (Front.amount_nonneg ..)

theorem normalMass_eq (h : RayBudget n M E (RatioBand.strip a b) e B)
    (hs : SignedBand a b) : normalMass n M E = cutMass 0 (frontSum n M E) := by
  have hc (i : Fin 5) : ContinuousOn (sumSq n (fun x => W M E x i)) (RatioBand.strip a b) :=
    fun _ hx => (sumSq_cont (contDiffAt_pi.mp
      ((h.reserve hx).W_reg.of_le (Nat.cast_le.mpr (Nat.le_succ n))) i)).continuousWithinAt
  unfold normalMass Front.amount cutMass frontSum
  erw [integral_add (cut_finite hs.zero (hc 3)) (cut_finite hs.zero (hc 4))]
  rfl

theorem density_point (hn : 6 ≤ n) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 ≤ A ∧ ∀ {M E a b e B},
      RayBudget n M E (RatioBand.strip a b) e B → SignedBand a b → 0 ≤ B → B ≤ δ →
      (∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt M E x) →
      ∀ (C : Cutoff), ∀ w ∈ chartLabels, frontSum n M E (atRatio 0 w) ≤
        A * faceValue n C M E (sloped 0) (atRatio 0 w) := by
  obtain ⟨δ,hδ,hd⟩ := density_on_front hn
  obtain ⟨A,hA,ha⟩ := front_inverse n broad_compact broad_patch
  have ht := partition_base
  refine ⟨δ,A*64/Real.smoothTransition (2/9),hδ,by positivity,?_⟩
  intro M E a b e B h hs hB hb hf C w hw
  let y := atRatio 0 w
  have hy := atRatio_mem hs.zero hw
  have hg : y ∈ broad := strip_broad (by norm_num) le_rfl (hs.full hy)
  have he := hf _ hy (front_zero w)
  apply (ha hg (h.reserve hy) he.front).trans
  have hp := partition_bound (show angles y ∈ disk from unit_mem a b hy)
  have hq := hd h hs hB hb w hw
  have hh : 1 ≤ 64 * M.volumeDensity y := by unfold y; linarith
  have hv : 1 ≤ y 1 := hw.1.1
  have hu : 0 ≤ uHierarchy n M E y := Finset.sum_nonneg fun _ _ => uDensity_nonneg ..
  have hl : 1 ≤ 64 * M.volumeDensity y * (partition y/Real.smoothTransition (2/9)) * y 1 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hh ((one_le_div ht).mpr hp)) hv
  apply (le_mul_of_one_le_left (mul_nonneg hA hu) hl).trans_eq
  have h₀ (u : Vec) : sloped 0 u = u 0 := by simp [sloped]
  change _ = _ * faceValue n C M E (sloped 0) y
  rw [faceValue,localize,h₀,Pi.smul_apply,smul_eq_mul,hierarchical_u he]
  ring

theorem normalFlux_nonneg (hw : Window n M N E F a b) (hs : SignedBand a b)
    (hm : ∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt M E x)
    (ho : ∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt N F x)
    (C : Cutoff) : 0 ≤ normalFlux n C M E :=
  setIntegral_nonneg wide_compact.measurableSet (positive_front hw hs hm ho C)

theorem normal_payment (hn : 6 ≤ n) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 ≤ A ∧ ∀ {M N E F a b e B},
      RayBudget n M E (RatioBand.strip a b) e B → SignedBand a b → 0 ≤ B → B ≤ δ →
      Window n M N E F a b →
      (∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt M E x) →
      (∀ x ∈ RatioBand.strip a b, x 0 = 0 → FrontAt N F x) →
      ∀ C : Cutoff, normalMass n M E ≤ A * normalFlux n C M E := by
  obtain ⟨δ,A,hδ,hA,ha⟩ := density_point hn
  refine ⟨δ,A,hδ,hA,?_⟩
  intro M N E F a b e B h hs hB hb hw hf hg C
  have hh : chartLabels ⊆ wide := fun _ hy => ⟨hy.1,Front.inner hy.2⟩
  have hi : IntegrableOn (faceValue n C M E (sloped 0) ∘ atRatio 0) wide :=
    (window_cont hw C (sloped 0) hs.zero).integrableOn_compact wide_compact
  have hj := cut_finite hs.zero (show ContinuousOn (frontSum n M E) _ from
    fun _ hx => (h.reserve hx).frontSum_cont.continuousWithinAt)
  have ht := setIntegral_mono_set hi
    ((ae_restrict_mem wide_compact.measurableSet).mono (positive_front hw hs hf hg C))
    (Eventually.of_forall (fun _ hx => hh hx))
  rw [normalMass_eq h hs]
  apply le_trans (setIntegral_mono_on hj ((hi.mono_set hh).const_mul A)
    labels_compact.measurableSet (ha h hs hB hb hf C))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ht hA

end Vacuum.Geometry.Spin.Spherical.Launch
