module

public import Vacuum.Flow.Series

/-!
# Transporting estimates to the variational system

A fixed linear projection selects the position variables at which the
field is sampled. A smooth function of its value and the original
state forms the new right hand side. Applied to the first jet this
takes the full equation into the coupled variation equation.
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

def combine (H : Y →L[ℝ] X) (φ : Y × E → V) (f : ℝ → X → E) (t : ℝ) (z : Y) :=
  φ (z,f t (H z))

variable {H : Y →L[ℝ] X} {φ : Y × E → V}

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem Base.map (h : Base l a b S F f) (hu : IsCompact U) (hm : MapsTo H U S)
    (hc : Continuous φ) :
    Base l a b U (fun i => combine H φ (F i)) (combine H φ f) := by
  let k := fun p : ℝ × Y => (p.1,H p.2)
  have hK : Continuous k := continuous_fst.prodMk (H.continuous.comp continuous_snd)
  have hM : MapsTo k (strip a b U) (strip a b S) := fun _ hz => ⟨hz.1,hm hz.2⟩
  have hd := continuousOn_snd.prodMk (h.ref.comp hK.continuousOn hM)
  refine ⟨hc.comp_continuousOn hd,?_,?_⟩
  · filter_upwards [h.app] with i hi
    exact hc.comp_continuousOn (continuousOn_snd.prodMk (hi.comp hK.continuousOn hM))
  · have hi : TendstoUniformlyOn (fun _ : ι => @Prod.snd ℝ Y) Prod.snd l (strip a b U) :=
      tendstoUniformlyOn_iff.mpr (fun _ he => Eventually.of_forall fun _ _ _ => by simpa)
    have ht := (h.limit.comp k).mono hM
    exact Geometry.compact_composition (isCompact_Icc.prod hu) (Band.uniform_pair hi ht)
      hd φ (fun _ _ => hc.continuousAt)

def nextMap (H : Y →L[ℝ] X) (φ : Y × E → V) (p : Y × E × (X →L[ℝ] E)) :=
  (φ (p.1,p.2.1),(fderiv ℝ φ (p.1,p.2.1)).comp
    ((ContinuousLinearMap.id ℝ Y).prod (p.2.2.comp H)))

theorem next_smooth (hc : ContDiff ℝ (n+1 : ℕ) φ) :
    ContDiff ℝ n (nextMap H φ) := by
  have hl : (n:WithTop ℕ∞) + 1 ≤ ((n+1:ℕ):WithTop ℕ∞) := by simp
  have h₀ := hc.of_le (le_trans le_self_add hl)
  have h₁ := hc.fderiv_right hl
  let R : ((Y →L[ℝ] Y) × (Y →L[ℝ] E)) ≃L[ℝ] (Y →L[ℝ] Y × E) :=
    ContinuousLinearMap.prodL ℝ
  have hu : ContDiff ℝ n (fun p : Y × E × (X →L[ℝ] E) => (p.1,p.2.1)) := by fun_prop
  exact (h₀.comp hu).prodMk ((h₁.comp hu).clm_comp
    (R.contDiff.comp (contDiff_const.prodMk
      (contDiff_snd.snd.clm_comp contDiff_const))))

theorem lift_map (hf : Active a b S f) (hm : MapsTo H U S)
    (hc : ContDiff ℝ (n+1 : ℕ) φ) :
    Active a b U (combine H φ f) ∧
      Agree a b U (combine H (nextMap H φ) (first f)) (first (combine H φ f)) := by
  have hd := hc.differentiable (by norm_cast)
  have hh (t : ℝ) (ht : t ∈ Icc a b) (z : Y) (hz : z ∈ U) :
      ∀ᶠ y in 𝓝 z, HasFDerivAt (combine H φ f t)
        (combine H (nextMap H φ) (first f) t y).2 y := by
    filter_upwards [H.continuous.continuousAt.eventually (hf t ht _ (hm hz))] with y hy
    exact (hd _).hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk
      (hy.hasFDerivAt.comp y H.hasFDerivAt))
  exact ⟨fun t ht z hz => (hh t ht z hz).mono fun _ hy => hy.differentiableAt,
    fun t ht z hz => (hh t ht z hz).mono fun _ hy => Prod.ext rfl hy.fderiv.symm⟩

theorem Jets.map (h : Jets l a b S n F f) (hu : IsCompact U) (hm : MapsTo H U S)
    (hc : ContDiff ℝ n φ) :
    Jets l a b U n (fun i => combine H φ (F i)) (combine H φ f) := by
  induction n generalizing E V with
  | zero => exact Jets.zero.mpr (h.base.map hu hm hc.continuous)
  | succ n ih =>
    obtain ⟨h0,hr,hi,h₁⟩ := Jets.succ.mp h
    have hv := lift_map hr hm hc
    have hw := hi.mono fun _ hh => lift_map hh hm hc
    exact Jets.succ.mpr ⟨h0.map hu hm hc.continuous,hv.1,
      hw.mono fun _ h' => h'.1,
      (ih h₁ (next_smooth hc)).congr hv.2 (hw.mono fun _ h' => h'.2)⟩

end Vacuum.Flow
