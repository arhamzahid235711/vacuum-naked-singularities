module

public import Vacuum.Global.TransportTube

/-!
# Solving through the level with exact agreement on the known side

This is a transport equation with arbitrary Banach target. Equality
on the level follows by continuity. The construction uses the past
restriction of the germ only, despite having a smooth representative.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p U : R4} {L : R4 → ℝ} {f : R4 × E → E} {g : R4 → E}
  {F : ℝ × R4 × E → R4 × E}

namespace Plane

def point (B : Plane) (g : R4 → E) (x : R4) := (B.base x,g (B.base x))
def value (B : Plane) (F : ℝ × R4 × E → R4 × E) (g : R4 → E) (x : R4) :=
  (F (B.time x,B.point g x)).2

variable {B : Plane} {x : R4}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem point_eq (B : Plane) (g : R4 → E) (x : R4) (t : ℝ) :
    B.point g (line x B.U t) = B.point g x := by
  simp only [point,B.translated_base]

theorem value_regular (hg : ContDiffAt ℝ 2 g (B.base x)) (hs : 0 ≤ B.time x)
    (hh : Tube F f B.U (B.point g x) (B.time x)) :
    ContDiffAt ℝ 2 (B.value F g) x := by
  have hb : ContDiffAt ℝ 2 B.base x := B.base_smooth.contDiffAt.of_le (by norm_num)
  have ht : ContDiffAt ℝ 2 B.time x := B.time_smooth.contDiffAt.of_le (by norm_num)
  have hp : ContDiffAt ℝ 2 (B.point g) x := hb.prodMk (hg.comp _ hb)
  exact ((hh.2 _ (right_mem_Icc.mpr hs)).1.comp (f := fun x => (B.time x,B.point g x)) x
    (ht.prodMk hp)).snd

theorem value_solves (hg : ContDiffAt ℝ 2 g (B.base x)) (hs : 0 ≤ B.time x)
    (hh : Tube F f B.U (B.point g x) (B.time x)) :
    solves B.U f (B.value F g) x := by
  have hd := (value_regular hg hs hh).differentiableAt (by norm_num)
  refine ⟨hd,?_⟩
  have hv := (ContinuousLinearMap.snd ℝ R4 E).hasFDerivAt.comp_hasDerivAt _
    (hh.2 _ (right_mem_Icc.mpr hs)).2.2
  have hz : HasDerivAt (fun t : ℝ => B.time x + t) 1 0 :=
    (hasDerivAt_id' (0:ℝ)).const_add _
  have hα : HasDerivAt (B.value F g ∘ line x B.U) (fderiv ℝ (B.value F g) x B.U) 0 := by
    have h₀ : HasFDerivAt (B.value F g) (fderiv ℝ (B.value F g) x) (line x B.U 0) :=
      by rw [line_zero]; exact hd.hasFDerivAt
    exact h₀.comp_hasDerivAt _ (line_deriv _ _ _)
  have hstep : F (B.time x,B.point g x) = (x,B.value F g x) :=
    Prod.ext ((hh.base hs).trans (B.destination _)) rfl
  apply hα.unique
  have h₂ : HasDerivAt (fun t => (F (t,B.point g x)).2)
      (f (x,B.value F g x)) (B.time x + 0) := by
    rw [add_zero,← hstep]
    exact hv
  have h₃ := h₂.scomp 0 hz
  rw [one_smul] at h₃
  apply h₃.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    simp only [Function.comp_apply,value,B.translated_time,B.point_eq]

theorem value_agrees (hs : 0 ≤ B.time x)
    (hh : Tube F f B.U (B.point g x) (B.time x))
    (hg : ∀ t ∈ Icc 0 (B.time x), solves B.U f g (line (B.base x) B.U t)) :
    B.value F g x = g x := by
  let a := line (B.base x) B.U
  have he := ode_match (F := field B.U f) (α := fun t => F (t,B.point g x))
    (β := fun t => (a t,g (a t))) isPreconnected_Icc (left_mem_Icc.mpr hs)
    (by rw [hh.1]; simp only [a,line_zero,point])
    (fun t ht => (hh.2 t ht).2.1) (fun t ht => (hh.2 t ht).2.2.hasDerivWithinAt)
    (fun t ht => (hg t ht).along.hasDerivWithinAt)
  have ho := congrArg Prod.snd (he (right_mem_Icc.mpr hs))
  dsimp only at ho
  rw [show a (B.time x) = x from B.destination _] at ho
  exact ho

end Plane

theorem characteristic_tube {Q : R4 → Prop} (hq : ∀ᶠ x in 𝓝 p, Q x) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p), ∀ t ∈ Icc 0 z.1, Q (line z.2 U t) := by
  apply shrinking_segments (Q := fun z => Q (line z.2 U z.1))
  have ht : Continuous (fun z : ℝ × R4 => line z.2 U z.1) :=
    continuous_snd.add (continuous_fst.smul continuous_const)
  have hc : Tendsto (fun z : ℝ × R4 => line z.2 U z.1) (𝓝 (0,p)) (𝓝 p) := by
    simpa only [line_zero] using ht.tendsto (0,p)
  exact hc.eventually hq

theorem transport [CompleteSpace E] (hL : transverse L U p)
    (hf : ContDiffAt ℝ 2 f (p,g p)) (hg : ContDiffAt ℝ 2 g p)
    (hh : ∀ᶠ x in 𝓝 p, L p < L x → solves U f g x) :
    ∃ u : R4 → E, ContDiffAt ℝ 2 u p ∧ u p = g p ∧
      ∀ᶠ x in 𝓝 p, solves U f u x ∧ (L p < L x → u x = g x) := by
  have hF : ContDiffAt ℝ (2:ℕ) (field U f) (p,g p) := by
    unfold field
    simpa using (contDiffAt_const (c := U)).prodMk hf
  obtain ⟨F,h⟩ := Paths.smooth_flow hF (by decide)
  have ht : Tendsto (fun z : ℝ × R4 => (z.1,z.2,g z.2))
      (𝓝 (0,p)) (𝓝 (0,p,g p)) :=
    continuousAt_fst.prodMk (continuousAt_snd.prodMk (hg.continuousAt.comp continuousAt_snd))
  have hn := ht.eventually (flow_tube h hf)
  have hr := (continuousAt_snd (p := ((0:ℝ),p))).tendsto.eventually (hg.eventually (by norm_num))
  have hb := characteristic_tube (U := U) (hL.near.and hh)
  obtain ⟨B,hB,hp⟩ := choose_plane hL (hr.and (hn.and hb))
  subst U
  let u := B.value F g
  have hu : ContDiffAt ℝ 2 u p :=
    Plane.value_regular hp.self_of_nhds.2.2.1 hp.self_of_nhds.1.le hp.self_of_nhds.2.2.2.1
  have hgood : ∀ᶠ x in 𝓝 p, solves B.U f u x ∧ (L p < L x → u x = g x) := by
    filter_upwards [hp] with x hx
    obtain ⟨hpos,_,hreg,hT,hP⟩ := hx
    refine ⟨Plane.value_solves hreg hpos.le hT,fun hx' => ?_⟩
    apply Plane.value_agrees hpos.le hT
    intro t ht'
    have hle := line_anti (fun t ht => (hP t ht).1) ht' (right_mem_Icc.mpr hpos.le) ht'.2
    rw [Function.comp_apply,B.destination] at hle
    exact (hP t ht').2 (hx'.trans_le hle)
  have hfreq := frequent_strict (hL.1.differentiableAt (by norm_num)) hL.2
  have he := tendsto_nhds_unique_of_frequently_eq hu.continuousAt.tendsto hg.continuousAt.tendsto
    ((hfreq.and_eventually hgood).mono fun _ h' => h'.2.2 h'.1)
  exact ⟨u,hu,he,hgood⟩

end Vacuum.Global.Restart
