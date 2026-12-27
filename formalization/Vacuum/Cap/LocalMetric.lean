module

public import Vacuum.Cap.LocalSelection

/-!
Reconstruct one Lorentz metric and tetrad on the entire open
regular region of an angular chart from local extractions.
The domain of the approximants need only exhaust it locally.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Set Filter Topology

structure Framed (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ) (U : Set Vec) : Prop where
  openSet : IsOpen U
  fields : ∀ x ∈ U, ∀ᶠ j in atTop, NullAt (M j) (E j) x ∧ (M j).IsVacuum
  metric : ∀ x ∈ U, ∀ i l, Settled false (k+2) (fun j => entry (M j) i l) x
  frame : ∀ x ∈ U, ∀ i l, Settled false (k+1) (fun j z => E j i z l) x

structure Realized (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ) (U : Set Vec)
    (L : Lorentz) (A : Tetrad) : Prop where
  domain : L.domain = U
  vacuum : L.IsVacuum
  moving : ∀ x ∈ U, ∀ y : ℕ → Vec, Tendsto y atTop (𝓝 x) → MovingFrame M L E A k y x

def metricLimit (M : ℕ → Lorentz) (x : Vec) : Bilinear :=
  tensor fun i l => profileAt (fun j => entry (M j) i l) [] x

def frameLimit (E : ℕ → Tetrad) : Tetrad :=
  fun i z l => profileAt (fun j w => E j i w l) [] z

variable {M : ℕ → Lorentz} {L : Lorentz} {E : ℕ → Tetrad} {A : Tetrad}
    {k n : ℕ} {y : ℕ → Vec} {x : Vec} {U : Set Vec}

theorem Framed.tensor (h : Framed M E k U) (hx : x ∈ U) (hy : Tendsto y atTop (𝓝 x)) :
    Track (k+2) y x (fun j => (M j).g) (metricLimit M) := by
  apply Track.columns
  intro i
  apply Track.columns
  intro l
  simp only [metricLimit,tensor_entry]
  exact (h.metric x hx i l).track hy

theorem Framed.tetrad (h : Framed M E k U) (hx : x ∈ U) (hy : Tendsto y atTop (𝓝 x)) (i : Slot) :
    Track (k+1) y x (fun j => E j i) (frameLimit E i) :=
  Track.vector fun l => (h.frame x hx i l).track hy

theorem MovingFrame.ricci (h : MovingFrame M L E A k y x)
    (hr : ∀ᶠ j in atTop, y j ∈ (M j).domain ∧ (M j).IsVacuum) (v w : Vec) :
    L.ric x v w = 0 := by
  have hh : Tendsto (fun j => (M j).ric (y j) v w) atTop (𝓝 (L.ric x v w)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((h.metric.curvature h.inside (Track.const (axis i))
      (Track.const v) (Track.const w)).linear (coord i)).values
  exact tendsto_nhds_unique hh
    (tendsto_const_nhds.congr' (hr.mono fun _ hj => (hj.2 _ hj.1 v w).symm))

theorem Framed.realize (h : Framed M E k U) :
    ∃ L : Lorentz, L.g = metricLimit M ∧ Realized M E k U L (frameLimit E) := by
  have hg (x : Vec) (hx : x ∈ U) :=
    (h.tensor hx (y:=fun _ => x) tendsto_const_nhds)
  have he (x : Vec) (hx : x ∈ U) (i : Slot) :=
    (h.tetrad hx (y:=fun _ => x) tendsto_const_nhds i)
  have hn (x : Vec) (hx : x ∈ U) :
      ∃ R : Vec ≃L[ℝ] Vec, ∀ v w, metricLimit M x (R v) (R w) = minkowski v w :=
    signature (E:=fun j i => E j i x) (e:=fun i => frameLimit E i x)
      (hg x hx).values (fun i => (he x hx i).values)
      ((h.fields _ hx).mono fun _ hj => hj.1.gram)
  let L : Lorentz := ⟨U,h.openSet,metricLimit M,
    fun x hx => (hg x hx).target.of_le (by exact_mod_cast (show 2 ≤ k+2 by omega)),hn⟩
  have hm (x : Vec) (hx : x ∈ U) (y : ℕ → Vec) (hy : Tendsto y atTop (𝓝 x)) :
      MovingFrame M L E (frameLimit E) k y x :=
    ⟨hy,hx,h.tensor hx hy,h.tetrad hx hy⟩
  refine ⟨L,rfl,rfl,?_,hm⟩
  intro x hx
  exact (hm x hx (fun _ => x) tendsto_const_nhds).ricci
    ((h.fields _ hx).mono fun _ hj => ⟨hj.1.inside,hj.2⟩)

end Vacuum.Cap
