module

public import Vacuum.Cap.Facing

/-!
# Contact from the regular side suffices on the open part of the front

In particular one need not prove convergence from the negative region
at a temporal endpoint in that endpoint's normalized chart. The proof
compares the values in a common marking. Tangential derivatives follow
by differentiation on the open cut and continuity at its boundary.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

def Matched (M : ℕ → Lorentz) (E : ℕ → Tetrad) (N : ℕ → Lorentz) (H : ℕ → Tetrad) :=
  ∀ x ∈ Base.center, x 0 = 0 → ∀ t, traceJet M E t [] x = traceJet N H t [] x

variable {M N : ℕ → Lorentz} {E H : ℕ → Tetrad} {k l : ℕ} {U V : Set Vec}
    {L R : Lorentz} {A B : Tetrad} {w : List Slot}

theorem Base.traces {x : Vec} (hx : x ∈ Base.center) :
    slice true 0 x ∈ Base.center := by
  rw [Base.center,mem_ofPred_eq,slice_true_other _ _ 1 (by decide),
    slice_true_other _ _ 2 (by decide),slice_true_other _ _ 3 (by decide)]
  exact hx

theorem interior_jet {x : Vec} {F G : ℕ → Vec → ℝ} (hx : x ∈ Base.center) (hu : x 0 = 0)
    (hf : Settled true k F x) (hg : Settled true l G x)
    (hm : ∀ y ∈ Base.center, y 0 = 0 → profileAt F [] y = profileAt G [] y)
    (hk : Admits true k w) (hl : Admits true l w) :
    profileAt F w x = profileAt G w x := by
  rw [← hf.slice hk,← hg.slice hl,hu]
  apply Ordinary.jet_germ
  exact (Base.open_center.eventually_mem hx).mono fun _ hy =>
    hm _ (Base.traces hy) (slice_true_zero ..)

variable (h : Facing M E k) (g : Facing N H l) (p : Scope M E k U L A) (q : Scope N H l V R B)
    (he : Matched M E N H)

include h g p q

theorem match_from_regular
    (hm : ∀ x ∈ Base.center, x 0 = 0 →
      ∃ y z : ℕ → Vec, Tendsto y atTop (𝓝 x) ∧ Tendsto z atTop (𝓝 x) ∧
        (∀ᶠ j in atTop, y j ∈ U) ∧ (∀ᶠ j in atTop, z j ∈ V) ∧
        ∀ t : U1, Tendsto (fun j => t.value L A (y j) - t.value R B (z j)) atTop (𝓝 0)) :
    Matched M E N H := by
  intro x hx hu t
  obtain ⟨y,z,hy,hz,ha,hb,ht⟩ := hm x hx hu
  have hj (b : Bool) :
      profileAt (observable M E t b) [] x = profileAt (observable N H t b) [] x := by
    have h₁ := (((h.center x hx hu t b).continuous (admits_nil ..)).tendsto.comp hy).sub
      (((g.center x hx hu t b).continuous (admits_nil ..)).tendsto.comp hz)
    have h₂ := (part b).continuous.continuousAt.tendsto.comp (ht t)
    simp only [Function.comp_def,map_sub,map_zero] at h₂
    apply sub_eq_zero.mp
    refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
    filter_upwards [ha,hb] with j hj gj
    have ht' := congrArg (part b) (p.realized.value hj t)
    have hu' := congrArg (part b) (q.realized.value gj t)
    cases b <;> exact congrArg₂ (· - ·) ht' hu'
  exact Complex.ext (hj false) (hj true)

include he

theorem Matched.all (hk : Admits true k w) (hl : Admits true l w)
    (x : Vec) (hx : x ∈ working) (hu : x 0 = 0) (t : U1) :
    traceJet M E t w x = traceJet N H t w x := by
  have hr : Tendsto (Base.ray x) (𝓝[>] (0:ℝ)) (𝓝[working] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Base.approaching x,?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact Base.center_mem (Base.open_face hx hu hr).1 (Base.open_face hx hu hr).2
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.continuous p t hk _ hx).tendsto.comp hr)
    ((g.continuous q t hl _ hx).tendsto.comp hr) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r h'
  obtain ⟨hz,h₀⟩ := Base.open_face hx hu h'
  have hi (b : Bool) := interior_jet hz h₀
    (h.center _ hz h₀ t b) (g.center _ hz h₀ t b) (fun y hy hy' => by
      have ha := congrArg (part b) (he y hy hy' t)
      cases b <;> exact ha) hk hl
  exact Complex.ext (hi false) (hi true)

theorem Matched.shared : Shared M E N H :=
  Matched.all h g p q he (admits_nil ..) (admits_nil ..)

theorem Matched.tied (t : U1) :
    Tied (t.value L A - t.value R B) :=
  tied_of_extensions (h.continuous p t (admits_nil ..)) (g.continuous q t (admits_nil ..))
    (fun x hx hu => Matched.shared h g p q he x hx hu t)
    (fun _ hx hu => ⟨p.realized.value (p.zone _ hx hu) t,
      q.realized.value (q.zone _ hx hu) t⟩)

theorem Matched.angle (t : U1) {i : Slot} (hi : Horizontal i) :
    Tied (D (axis i) (t.value L A - t.value R B)) := by
  have hw : 0 ∉ [i] := by rcases hi with rfl|rfl <;> decide
  have hk : Admits true k [i] := ⟨p.level,fun _ => hw⟩
  have hl : Admits true l [i] := ⟨q.level,fun _ => hw⟩
  apply ((h.continuous p t hk).sub (g.continuous q t hl)).congr
  intro x hx
  rw [Pi.sub_apply]
  by_cases hz : x 0 = 0
  · rw [closedValue,ite_eq_left hz,Matched.all h g p q he hk hl x hx hz t,sub_self]
  have ha := p.zone _ hx hz
  have hb := q.zone _ hx hz
  rw [closedValue,ite_eq_right hz,p.realized.angle ha t p.level hi,
    q.realized.angle hb t q.level hi]
  exact D_sub _ (((p.realized.point ha).observed t).target.differentiableAt
    (by have := p.level; simp; omega)) (((q.realized.point hb).observed t).target.differentiableAt
    (by have := q.level; simp; omega))

theorem Matched.common : Face.Common ⟨L,R,A,B⟩ :=
  ⟨Matched.tied h g p q he,fun _ hi => Matched.angle h g p q he .trace hi,
    fun _ hi => Matched.angle h g p q he .shear hi⟩

end Vacuum.Cap
