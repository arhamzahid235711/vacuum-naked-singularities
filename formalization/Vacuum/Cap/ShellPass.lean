module

public import Vacuum.Cap.ShellData

/-!
Passage to the full positive-shell inputs, including the mixed
majorant of the actual extreme curvature, on a regular covering
with the common edge traces.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology MeasureTheory Comparison

variable {M N : ℕ → Lorentz} {E H : ℕ → Tetrad} {k l : ℕ} {U V : Set Vec}
    {L R : Lorentz} {A B : Tetrad} {ε : ℝ}

/-- Ordinary realization covering all points of the positive
working set off u=0. No extension of the crossing bounds to an
open neighborhood of the four edges is required. -/
structure Scope (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ) (U : Set Vec)
    (L : Lorentz) (A : Tetrad) : Prop where
  level : 1 ≤ k
  zone : ∀ x ∈ working, x 0 ≠ 0 → x ∈ U
  realized : Realized M E k U L A

theorem Lens.scope (h : Lens M E k U L A) : Scope M E k U L A :=
  ⟨h.level,h.zone,h.realized⟩

theorem Scope.pass (h : Scope M E k U L A) (hp : ∀ᶠ j in atTop, ShellData (M j) (E j) ε) :
    ShellData L A ε := by
  have hm (x : Vec) (hx : x ∈ working) (hu : x 0 ≠ 0) := h.realized.point (h.zone x hx hu)
  refine ⟨?_,?_,?_⟩
  · intro x hx hu
    have ha := work_annular hx hu
    exact ⟨le_of_tendsto ((hm x hx hu).geometry ha.inside hu h.level)
        (hp.mono fun _ hj => (hj.point _ hx hu).1),
      le_of_tendsto ((hm x hx hu).light ha.inside hu h.level)
        (hp.mono fun _ hj => (hj.point _ hx hu).2)⟩
  · apply Fatou.integral (F:=fun j => curvatureSum 1 (W (M j) (E j))) (sq_nonneg _)
    · exact hp.mono fun j hj => ⟨hj.bulk.1,work_ae.mono fun _ hx =>
        curvatureSum_nonneg 1 _ (work_annular hx.1 hx.2),hj.bulk.2⟩
    · exact work_ae.mono fun _ hx => curvatureSum_nonneg 1 _ (work_annular hx.1 hx.2)
    exact work_ae.mono fun x hx =>
      (hm x hx.1 hx.2).curvature (work_annular hx.1 hx.2).inside hx.2 h.level
  apply Fatou.mixed (G:=fun j => Calc.extreme 1 (W (M j) (E j)))
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) (sq_nonneg _)
    (hp.mono fun _ hj => hj.slices)
  · exact work_ae.mono fun x hx =>
      (hm x hx.1 hx.2).extreme (work_annular hx.1 hx.2).inside hx.2 h.level
  exact Eventually.of_forall fun x => mul_nonneg (Band.pow_nonneg _) (sumSq_nonneg ..)

def Admitted (M : ℕ → Lorentz) (E : ℕ → Tetrad) (U : Set Vec) :=
  ∀ x ∈ U, ∀ᶠ j in atTop, PointGauge (M j) (E j) x

theorem Realized.gauge_near (h : Realized M E k U L A) (ha : Admitted M E U)
    {x : Vec} (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, PointGauge L A y := by
  have ho : IsOpen U := h.domain ▸ L.isOpen
  exact (ho.eventually_mem hx).mono fun _ hy => (h.point hy).gauge (ha _ hy)

theorem Scope.regular (h : Scope M E k U L A) (ha : Admitted M E U)
    (hk : 2 ≤ k) (x : Vec) (hx : x ∈ working) (hu : x 0 ≠ 0) : ClassicalAt L A 1 x :=
  (h.realized.point (h.zone x hx hu)).classical
    (h.realized.gauge_near ha (h.zone x hx hu)) h.realized.vacuum (work_annular hx hu) hk

theorem Scope.small (h : Scope M E k U L A) (ha : Admitted M E U) (hk : 2 ≤ k)
    (hc : ShellData L A ε) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (x : Vec) (hx : x ∈ working) (hu : x 0 ≠ 0) : SmallFields L A 1 x ε :=
  ⟨h.regular ha hk _ hx hu,le_rfl,⟨work_annular hx hu,hε,(hc.point _ hx hu).1⟩,he⟩

theorem Scope.pair (h : Scope M E k U L A) (g : Scope N H l V R B)
    (ha : Admitted M E U) (hb : Admitted N H V) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hp : ∀ᶠ j in atTop, ShellData (M j) (E j) ε)
    (hq : ∀ᶠ j in atTop, ShellData (N j) (H j) ε)
    (hε : 0 ≤ ε) (he : ε ≤ 1/32768) (ht : Face.Common ⟨L,R,A,B⟩) :
    Face.Pair ⟨L,R,A,B⟩ 1 ε := by
  have hs : ε ≤ 1 := he.trans (by norm_num)
  have hu := h.pass hp
  have hv := g.pass hq
  exact ⟨⟨he,fun x hx hz =>
    ⟨h.small ha hk hu hε hs x hx hz,g.small hb hl hv hε hs x hx hz⟩,
    fun x hx hz => (hu.point x hx hz).2,fun x hx hz => (hv.point x hx hz).2,
    ht,hu.bulk.1,hv.bulk.1,hv.slices⟩,hu.slices⟩

end Vacuum.Cap
