module

public import Vacuum.Flow.Optical

/-!
# The affine slope never changes sign

The integrating factor gives positivity from the incoming value. No
clock condition inside the band is imposed on any repaired solution.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow.Optical

universe u

variable {Y E : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : (ℝ × Y) ≃L[ℝ] E} {δ a b u₀ t : ℝ}
    {Γ : ℝ → Y → Symbol E} {y : ℝ → Phase Y}

theorem scalar_solution {B j : ℝ → ℝ} (hc : ContinuousOn B (Icc a b))
    (hj : ∀ t ∈ Icc a b, HasDerivWithinAt j (B t*j t) (Icc a b) t)
    (ht : t ∈ Icc a b) :
    j t = j a * Real.exp (∫ s in a..t, B s) := by
  have hab := ht.1.trans ht.2
  let A s := B (projIcc a b hab s)
  have hA : Continuous A := hc.domRestrict.comp continuous_projIcc
  have he : EqOn A B (Icc a b) := fun s hs => by simp [A,projIcc_of_mem _ hs]
  let g s := j a * Real.exp (∫ x in a..s, A x)
  have hg : Solves (fun t y => B t*y) a b g := by
    intro s hs
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hA.intervalIntegrable a s) (hA.stronglyMeasurableAtFilter _ _) hA.continuousAt
    have h := (hd.exp.const_mul (j a)).hasDerivWithinAt (s := Icc a b)
    rw [he hs] at h
    unfold g
    convert h using 1
    ring
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl (s : ℝ) (hs : s ∈ Icc a b) :
      LipschitzOnWith ⟨|K|,abs_nonneg _⟩ (fun y => B s * y) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right ((hK s hs).trans (le_abs_self K)) dist_nonneg
  have hu : Solves (fun t y => B t*y) a b j := hj
  have hw := hu.unique hg (mapsTo_univ _ _) (mapsTo_univ _ _) hl (by simp [g]) ht
  rw [hw]
  unfold g
  rw [intervalIntegral.integral_congr (f := A) (g := B)
    (he.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))]

theorem positive {S : Set Y} (h : Solves (equation e δ Γ) a b y)
    (hc : ContinuousOn (Function.uncurry Γ) (strip a b S))
    (hm : ∀ t ∈ Icc a b, (y t).1.1 ∈ S)
    (h0 : 0 < (y a).2.2) (ht : t ∈ Icc a b) : 0 < (y t).2.2 := by
  let B := fun t => -(kick e δ (y t) (Γ t (y t).1.1)).1 / δ
  have hp : ContinuousOn (fun t => Γ t (y t).1.1) (Icc a b) :=
    hc.comp (continuousOn_id.prodMk h.cont.fst.fst) (fun _ ht => ⟨ht,hm _ ht⟩)
  have hv : ContinuousOn (fun t => velocity e δ (y t)) (Icc a b) :=
    e.continuous.comp_continuousOn (continuousOn_const.prodMk h.cont.snd.fst)
  have hB : ContinuousOn B (Icc a b) :=
    (e.symm.continuous.comp_continuousOn ((hp.clm_apply hv).clm_apply hv)).fst.neg.div_const _
  have hd : ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun w => (y w).2.2) (B s * (y s).2.2) (Icc a b) s :=
    fun _ hs => (h _ hs).snd.snd
  exact (scalar_solution hB hd ht).symm ▸ mul_pos h0 (Real.exp_pos _)

variable {ι : Type*} {l : Filter ι} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {S : Set Y} {R : Set (Phase Y)} {Z : ℝ → X → Phase Y}
  {A : ι → ℝ → X → Phase Y} {p : X → Phase Y} {P : ι → X → Phase Y}
  {G : ι → ℝ → Y → Symbol E} {n : ℕ}

omit [NormedSpace ℝ X] in
theorem joint_lower (h : Bunch a b K R (equation e δ Γ) p Z)
    (hc : ContinuousOn (Function.uncurry Γ) (strip a b S)) (hm : MapsTo project R S)
    (h0 : ∀ x ∈ K, 0 < (p x).2.2) (hk : IsCompact K)
    (hu : Base l a b K A Z) :
    ∃ m : ℝ, 0 < m ∧ (∀ t ∈ Icc a b, ∀ x ∈ K, m ≤ (Z t x).2.2) ∧
      ∀ᶠ i in l, ∀ t ∈ Icc a b, ∀ x ∈ K, m ≤ (A i t x).2.2 := by
  have hp (z : ℝ × X) (hz : z ∈ strip a b K) : 0 < (Z z.1 z.2).2.2 :=
    positive (h.solution _ hz.2) hc (fun _ ht => hm (h.mem ht hz.2))
      (by rw [h.initial _ hz.2]; exact h0 _ hz.2) hz.1
  by_cases hh : (strip a b K).Nonempty
  · obtain ⟨z,hz,hzmin⟩ := (isCompact_Icc.prod hk).exists_isMinOn hh hu.ref.snd.snd
    let w := (Z z.1 z.2).2.2
    have hw : 0 < w := hp z hz
    refine ⟨w/2,half_pos hw,fun t ht x hx =>
      (half_le_self hw.le).trans (hzmin (show (t,x) ∈ strip a b K from ⟨ht,hx⟩)),?_⟩
    filter_upwards [tendstoUniformlyOn_iff.mp hu.limit _ (half_pos hw)] with i hi t ht x hx
    have hd := hi (t,x) ⟨ht,hx⟩
    rw [Prod.dist_eq,Prod.dist_eq] at hd
    have hl : w ≤ (Z t x).2.2 := hzmin (show (t,x) ∈ strip a b K from ⟨ht,hx⟩)
    have hd' : dist (Z t x).2.2 (A i t x).2.2 < w / 2 :=
      (max_lt_iff.mp (max_lt_iff.mp hd).2).2
    rw [Real.dist_eq,abs_lt] at hd'
    linarith
  · exact ⟨1,one_pos,fun t ht x hx => (hh ⟨(t,x),ht,hx⟩).elim,
      Eventually.of_forall fun i t ht x hx => (hh ⟨(t,x),ht,hx⟩).elim⟩

end Vacuum.Flow.Optical
