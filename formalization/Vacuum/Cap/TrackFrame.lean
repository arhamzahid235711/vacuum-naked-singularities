module

public import Vacuum.Cap.TrackGeometry
public import Vacuum.Geometry.AnnularTile

/-!
Moving evaluation in the null tetrad. The limit of each curvature
component is derived from the twice differentiated metric. No
convergence of a putative auxiliary Weyl field is assumed.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology

namespace Track

variable {k : ℕ} {y : ℕ → Vec} {x : Vec} {F G : ℕ → Vec → ℝ} {f g : Vec → ℝ}

theorem make (h : Track k y x F f) (r : Track k y x G g) :
    Track k y x (fun p z => (⟨F p z,G p z⟩:ℂ)) (fun z => (⟨f z,g z⟩:ℂ)) := by
  have he (a b : ℝ) : (a:ℂ) + b * Complex.I = ⟨a,b⟩ :=
    Complex.re_add_im ⟨a,b⟩
  simpa only [he] using h.cplx.add (r.cplx.mul (const Complex.I))

theorem over (h : Track k y x F f) (c : ℝ) :
    Track k y x (fun p z => F p z / c) (fun z => f z / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (const _)

end Track

structure MovingFrame (M : ℕ → Lorentz) (L : Lorentz) (E : ℕ → Tetrad) (A : Tetrad)
    (k : ℕ) (y : ℕ → Vec) (x : Vec) : Prop where
  near : Tendsto y atTop (𝓝 x)
  inside : x ∈ L.domain
  metric : Track (k+2) y x (fun j => (M j).g) L.g
  frame : ∀ i, Track (k+1) y x (fun j => E j i) (A i)

namespace MovingFrame

variable {M : ℕ → Lorentz} {L : Lorentz} {E : ℕ → Tetrad} {A : Tetrad}
    {k : ℕ} {y : ℕ → Vec} {x : Vec}
    (h : MovingFrame M L E A k y x)

include h

theorem lower (i : Slot) :
    Track k y x (fun j => E j i) (A i) := (h.frame i).reduce (Nat.le_succ k)

theorem coordinate (i t : Slot) :
    Track k y x (fun j z => E j i z t) (fun z => A i z t) := (h.lower i).linear (coord t)

theorem rotation (i j l : Slot) :
    Track k y x (fun p => rot (M p) (E p) i j l) (rot L A i j l) := by
  have hc := (h.metric.reduce (Nat.le_succ (k+1))).cov h.inside (h.lower i) (h.frame j)
  exact ((h.metric.reduce (show k ≤ k+2 by omega)).apply hc).apply (h.lower l)

theorem component (i j l r : Slot) :
    Track k y x (fun p z => components (M p) (E p) z i j l r)
      (fun z => components L A z i j l r) :=
  h.metric.rm h.inside (h.lower i) (h.lower j) (h.lower l) (h.lower r)

theorem bivector (i j : Blade) :
    Track k y x (fun p z => blade (components (M p) (E p) z) i j)
      (fun z => blade (components L A z) i j) :=
  h.component (fstSlot i) (sndSlot i) (fstSlot j) (sndSlot j)

theorem weyl (i : Fin 5) :
    Track k y x (fun p z => W (M p) (E p) z i) (fun z => W L A z i) := by
  fin_cases i
  · exact (h.bivector 1 1).make (h.bivector 1 2)
  · exact ((h.bivector 0 1).over 2).make ((h.bivector 0 2).over 2)
  · exact ((h.bivector 0 0).over 4).make ((h.bivector 0 5).over 2)
  · exact ((h.bivector 0 3).neg.over 2).make ((h.bivector 0 4).over 2)
  exact (h.bivector 3 3).make (h.bivector 3 4).neg

theorem scalar (i : Slot) :
    Track k y x (fun p => shapeScalar (M p) (E p) i) (shapeScalar L A i) :=
  (((h.rotation 2 i 2).add (h.rotation 3 i 3)).over 2).make
    (((h.rotation 2 i 3).sub (h.rotation 3 i 2)).over 2)

theorem shear (i : Slot) :
    Track k y x (fun p => shapeShear (M p) (E p) i) (shapeShear L A i) :=
  (((h.rotation 2 i 2).sub (h.rotation 3 i 3)).over 2).make
    (((h.rotation 2 i 3).add (h.rotation 3 i 2)).over 2)

theorem upper :
    Track k y x (fun p => Cbar (M p) (E p)) (Cbar L A) :=
  (((h.rotation 2 1 2).sub (h.rotation 3 1 3)).over 2).make
    (((h.rotation 2 1 3).add (h.rotation 3 1 2)).neg.over 2)

theorem gain (i : Slot) :
    Track k y x (fun p => boost (M p) (E p) i) (boost L A i) :=
  (h.rotation i 0 1).neg.over 2

theorem corrected :
    Track k y x (fun p => correction (M p) (E p)) (correction L A) :=
  h.upper.mul (h.shear 0)

theorem pair (i : Slot) :
    Track k y x (fun p => Calc.second (M p) (E p) i) (Calc.second L A i) := by
  unfold Calc.second Spin.right
  apply (h.weyl i.succ).sub
  by_cases he : i = 1
  · simp only [ite_eq_left he]
    exact h.corrected
  simp only [ite_eq_right he]
  exact Track.const 0

theorem observed (t : U1) :
    Track k y x (fun p => t.value (M p) (E p)) (t.value L A) := by
  cases t with
  | screen i => exact (h.coordinate 2 i).make (h.coordinate 3 i)
  | shift i => exact (h.coordinate 1 i).cplx
  | boost => exact (h.gain 2).make (h.gain 3)
  | long => exact (h.gain 1).make (h.rotation 1 2 3)
  | spin => exact (h.rotation 3 2 3).make (h.rotation 2 2 3)
  | trace => exact h.scalar 0
  | outgoing => exact h.scalar 1
  | shear => exact h.shear 1
  | transverse => exact (h.rotation 1 1 2).make (h.rotation 1 1 3)
  | curvature i => exact h.pair i.succ

end MovingFrame

end Vacuum.Cap
