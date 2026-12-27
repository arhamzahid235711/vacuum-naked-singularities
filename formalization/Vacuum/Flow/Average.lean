module

public import Vacuum.Flow.Joint
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Parameter averages through all controlled orders

All differentiations are performed on ambient neighborhoods. The smaller
set can meet the axis on which the quotient being recovered is singular.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}

open MeasureTheory

def average (f : ℝ → X → E) (x : X) := ∫ t in Icc (0:ℝ) 1, f t x

omit [NormedSpace ℝ X] in
theorem average_dist {u v : ℝ → E} {C : ℝ}
    (hu : ContinuousOn u (Icc (0:ℝ) 1)) (hv : ContinuousOn v (Icc (0:ℝ) 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, dist (u t) (v t) ≤ C) :
    dist (∫ t in Icc (0:ℝ) 1, u t) (∫ t in Icc (0:ℝ) 1, v t) ≤ C := by
  rw [dist_eq_norm,← integral_sub hu.integrableOn_Icc hv.integrableOn_Icc]
  simpa only [Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,mul_one] using
    (norm_setIntegral_le_of_norm_le_const
      (f := fun t => u t - v t) (μ := volume) (s := Icc (0:ℝ) 1)
      measure_Icc_lt_top (C := C) fun t ht => by simpa only [dist_eq_norm] using h t ht)

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem intervalSlice (h : ContinuousOn (Function.uncurry f) (strip 0 1 S)) {x : X} (hx : x ∈ S) :
    ContinuousOn (fun t => f t x) (Icc (0:ℝ) 1) :=
  h.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht,hx⟩


omit [NormedSpace ℝ X] in
theorem average_continuous (hs : IsCompact S)
    (h : ContinuousOn (Function.uncurry f) (strip 0 1 S)) : ContinuousOn (average f) S := by
  have hu := uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hs).uniformContinuousOn_of_continuous h)
  intro x hx
  apply continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := hu _ (half_pos he)
  refine ⟨δ,hd,fun y hy hxy => lt_of_le_of_lt
    (average_dist (intervalSlice h hy) (intervalSlice h hx) ?_) (half_lt_self he)⟩
  intro t ht
  exact (hδ (t,y) ⟨ht,hy⟩ (t,x) ⟨ht,hx⟩ (by simpa using hxy)).le

theorem Base.average_zero (h : Base l 0 1 S F f) (hs : IsCompact S) :
    Data l S 0 (fun i => average (F i)) (average f) := by
  refine Data.of_continuous (average_continuous hs h.ref)
    (h.app.mono fun _ hh => average_continuous hs hh) (tendstoUniformlyOn_iff.mpr ?_)
  intro ε he
  filter_upwards [h.app,tendstoUniformlyOn_iff.mp h.limit _ (half_pos he)] with i hi hε x hx
  exact lt_of_le_of_lt (average_dist (intervalSlice h.ref hx) (intervalSlice hi hx)
    (fun t ht => (hε (t,x) ⟨ht,hx⟩).le)) (half_lt_self he)


variable [CompleteSpace E] {K : Set X}

theorem average_step (hc : ContinuousOn (Function.uncurry (first f)) (strip 0 1 S))
    (hd : Active 0 1 S f) (hk : K ⊆ interior S) :
    Active 0 0 K (fun _ => average f) ∧
    Agree 0 0 K (fun _ => average (first f)) (first (fun _ => average f)) := by
  have hu : MapsTo Prod.swap (S ×ˢ Icc (0:ℝ) 1) (strip 0 1 S) := fun _ hz => ⟨hz.2,hz.1⟩
  have h (x : X) (hx : x ∈ interior S) :
      DifferentiableAt ℝ (average f) x ∧ average (first f) x = seed (average f) x := by
    have hr : HasFDerivAt (average f) (∫ t in Icc (0:ℝ) 1, fderiv ℝ (f t) x) x :=
      hasFDerivAt_integral_of_continuousOn_fderiv (F := fun z t => f t z)
        (mem_interior_iff_mem_nhds.mp hx) isCompact_Icc measurableSet_Icc
        measure_Icc_lt_top.ne (Subset.refl _)
        (hc.fst.comp continuous_swap.continuousOn hu)
        (fun t ht y hy => (hd t ht y hy).self_of_nhds.differentiableWithinAt)
        (hc.snd.comp continuous_swap.continuousOn hu)
    refine ⟨hr.differentiableAt,?_⟩
    have hs := intervalSlice hc (interior_subset hx)
    change (∫ t in Icc (0:ℝ) 1, (f t x,fderiv ℝ (f t) x)) =
      (average f x,fderiv ℝ (average f) x)
    rw [hr.fderiv]
    exact integral_pair hs.fst.integrableOn_Icc hs.snd.integrableOn_Icc
  exact ⟨fun _ _ x hx => (isOpen_interior.eventually_mem (hk hx)).mono fun _ hy => (h _ hy).1,
    fun _ _ x hx => (isOpen_interior.eventually_mem (hk hx)).mono fun _ hy => (h _ hy).2⟩


theorem Jets.averaged (h : Jets l 0 1 S n F f) (hs : IsCompact S) (hk : K ⊆ interior S) :
    Data l K n (fun i => average (F i)) (average f) := by
  induction n generalizing E with
  | zero => exact (h.base.average_zero hs).mono (hk.trans interior_subset)
  | succ n ih =>
    obtain ⟨h0,hr,hi,h1⟩ := Jets.succ.mp h
    have hR := average_step h1.base.ref hr hk
    have hA := (h1.base.app.and hi).mono fun _ ha => average_step ha.1 ha.2 hk
    exact Jets.succ.mpr ⟨(h0.average_zero hs).base.mono (hk.trans interior_subset),
      hR.1,hA.mono fun _ hd => hd.1,(ih h1).congr hR.2 (hA.mono fun _ hd => hd.2)⟩

end Vacuum.Flow
