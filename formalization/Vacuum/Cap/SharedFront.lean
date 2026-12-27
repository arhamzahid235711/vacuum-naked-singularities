module

public import Vacuum.Cap.ClosedTrace
public import Vacuum.Cap.MixedPass
public import Vacuum.Cap.MeridianPull

/-!
Equality on a sequence of regular cuts of the two limits gives
the needed edge comparison. The approximants themselves need
not have equal data on any shared surface.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

variable {M N : ℕ → Lorentz} {E H : ℕ → Tetrad} {k l : ℕ} {U V : Set Vec}
    {L R : Lorentz} {A B : Tetrad}

theorem Lens.closure (h : Lens M E k U L A) {x : Vec} (hx : x ∈ working)
    {y : ℕ → Vec} (hy : Tendsto y atTop (𝓝 x)) (hu : ∀ᶠ j in atTop, y j ∈ U)
    (t : U1) (b : Bool) :
    Tendsto (fun j => part b (t.value L A (y j))) atTop
      (𝓝 (profileAt (observable M E t b) [] x)) := by
  have hh := ((h.traces.traces _ hx t b).continuous (admits_nil ..)).tendsto.comp hy
  refine hh.congr' (hu.mono fun j hj => ?_)
  have he := congrArg (part b) (h.realized.value hj t)
  cases b <;> exact he

theorem contact (h : Lens M E k U L A) (g : Lens N H l V R B)
    (he : ∀ x ∈ working, x 0 = 0 →
      ∃ y z : ℕ → Vec, Tendsto y atTop (𝓝 x) ∧ Tendsto z atTop (𝓝 x) ∧
        (∀ᶠ j in atTop, y j ∈ U) ∧ (∀ᶠ j in atTop, z j ∈ V) ∧
        ∀ t : U1, Tendsto (fun j => t.value L A (y j) - t.value R B (z j)) atTop (𝓝 0)) :
    Shared M E N H := by
  intro x hx hu t
  obtain ⟨y,z,hy,hz,ha,hb,ht⟩ := he x hx hu
  have hm (b : Bool) :
      profileAt (observable M E t b) [] x = profileAt (observable N H t b) [] x := by
    have h₁ := (h.closure hx hy ha t b).sub (g.closure hx hz hb t b)
    have h₂ := (part b).continuous.continuousAt.tendsto.comp (ht t)
    simp only [Function.comp_def,map_sub,map_zero] at h₂
    exact sub_eq_zero.mp (tendsto_nhds_unique h₁ h₂)
  exact Complex.ext (hm false) (hm true)

end Vacuum.Cap
