module

public import Vacuum.Exterior.DecayingIntegral

/-!
The stationary tensor and the finite-time solution from the same integral
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Metric
open scoped NNReal

namespace Forward
open Vacuum.Flow

namespace Travel

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b : X → X} {L : X → End E} (S : Travel b L)
  {f : X → E} {t : ℝ} {x : X} {K : Set X}

def inverse (S : Travel b L) (f : X → E) (x : X) :=
  -(∫ s in Ioi (0:ℝ), S.apply f s x)

def finite (S : Travel b L) (f : X → E) (t : ℝ) (x : X) :=
  -(∫ s in (0:ℝ)..t, S.apply f s x)

theorem advance_zero {g : X → E} (h : DifferentiableAt ℝ g x) :
    HasDerivWithinAt (fun t => S.apply g t x) (generator b L g x) (Ici 0) 0 := by
  have hh : DifferentiableAt ℝ g (S.x 0 x) := by rwa [S.start]
  have h₁ := hh.hasFDerivAt.comp_hasDerivWithinAt 0 (S.path x 0 le_rfl)
  have h₂ := (S.action x 0 le_rfl).clm_apply h₁
  simpa only [generator,apply,Function.comp_apply,S.start,S.initial,ContinuousLinearMap.comp_apply] using! h₂

theorem continuous (hf : Continuous f) (y : X) :
    ContinuousOn (fun s => S.apply f s y) (Ici 0) := by
  exact ContinuousOn.clm_apply (f := fun s => S.P s y)
    (fun t ht => (S.action y t ht).continuousWithinAt)
    (hf.comp_continuousOn (fun t ht => (S.path y t ht).continuousWithinAt))

theorem translate (g : ℝ → E) (s : ℝ) :
    (∫ t in Ioi (0:ℝ), g (s+t)) = ∫ t in Ioi s, g t := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi s).indicator g) s]
  apply integral_congr_ae
  filter_upwards with t
  simp [Set.indicator]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

theorem inverse_step (hb : ContDiff ℝ 1 b) (hL : ContDiff ℝ 1 L)
    (hi : ∀ y ∈ K, IntegrableOn (fun s => S.apply f s y) (Ioi (0:ℝ)))
    (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K) (ht : 0 ≤ t) (hx : x ∈ K) :
    S.apply (S.inverse f) t x = S.inverse f x + ∫ s in (0:ℝ)..t, S.apply f s x := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have he : (∫ s in Ioi 0, S.P t x (S.apply f s (S.x t x))) =
      ∫ s in Ioi t, S.apply f s x := by
    rw [← translate (fun u => S.apply f u x)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact (S.semigroup hb hL f ht (le_of_lt hu) x).symm
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (hi x hx) ht]
  unfold apply inverse
  rw [map_neg,← (S.P t x).integral_comp_comm (hi _ (hφ t ht hx))]
  rw [he]
  simp only [apply]
  abel


theorem inverse_equation (hb : ContDiff ℝ 1 b) (hL : ContDiff ℝ 1 L)
    (hf : Continuous f)
    (hi : ∀ y ∈ K, IntegrableOn (fun s => S.apply f s y) (Ioi (0:ℝ)))
    (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K) (hx : x ∈ K)
    (hd : DifferentiableAt ℝ (S.inverse f) x) :
    generator b L (S.inverse f) x = f x := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let g := fun u => S.apply f (max u 0) x
  have hc : Continuous g := (S.continuous hf x).comp_continuous (continuous_id.max continuous_const)
    (fun _ => le_max_right _ _)
  have hI : HasDerivAt (fun t => ∫ u in (0:ℝ)..t, g u) (g 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ha := (hI.const_add (S.inverse f x)).hasDerivWithinAt (s := Ici 0)
  have he (t : ℝ) (ht : t ∈ Ici 0) :
      S.apply (S.inverse f) t x = S.inverse f x + ∫ u in (0:ℝ)..t, g u := by
    rw [S.inverse_step hb hL hi hφ ht hx]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun u hu => by simp [g,max_eq_left hu.1]
  have hh := ha.congr he (he 0 le_rfl)
  have h₀ := uniqueDiffWithinAt_Ici (0:ℝ)
  refine ((S.advance_zero hd).derivWithin h₀).symm.trans ((hh.derivWithin h₀).trans ?_)
  simp [g,S.zero]


/-- On a forward-invariant set the integral solves the equation in
the interior and canonically fixes the full terminal-value family.
The same inverse works for scalar, one-form and shear transport. -/
theorem invert {n : ℕ} (hn : 1 ≤ n)
    (hb : ContDiff ℝ (n+1:ℕ) b) (hL : ContDiff ℝ (n+1:ℕ) L)
    (hf : ContDiff ℝ n f)
    (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K)
    {C d : ℝ} (hd : 0 < d)
    (hj : ∀ j ≤ n, ∀ t, 0 ≤ t → ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (S.apply f t) y‖ ≤ C * Real.exp (-d*t)) :
    (∀ y ∈ K, IntegrableOn (fun s => S.apply f s y) (Ioi (0:ℝ))) ∧
    ContDiffOn ℝ n (S.inverse f) (interior K) ∧
    (∀ y ∈ interior K, generator b L (S.inverse f) y = f y) ∧
    ∀ t, 0 ≤ t → ∀ y ∈ K,
      S.inverse f y - S.apply (S.inverse f) t y = S.finite f t y := by
  let F := Function.uncurry (S.apply f)
  have hr : Resolvent.regular F n :=
    fun _ ht _ => S.smooth_joint hb hL hf ht
  have hB : Resolvent.bounded F n K C d := fun j h t ht => hj j h t ht.le
  have hi (y) (hy : y ∈ K) : IntegrableOn (fun s => S.apply f s y) (Ioi (0:ℝ)) :=
    Resolvent.integrable hd hr hB hy
  have hc : ContDiffOn ℝ n (S.inverse f) (interior K) :=
    (Resolvent.smooth hr hB hd).neg
  have hb' : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hL' : ContDiff ℝ 1 L := hL.of_le (by simp)
  refine ⟨hi,hc,fun y hy => S.inverse_equation hb' hL' hf.continuous hi hφ
    (interior_subset hy) ?_,fun t ht y hy => ?_⟩
  · exact (hc.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by
      simp only [ne_eq,Nat.cast_eq_zero];omega)
  rw [S.inverse_step hb' hL' hi hφ ht hy,finite]
  abel

end Travel
end Forward
end Vacuum.Exterior
