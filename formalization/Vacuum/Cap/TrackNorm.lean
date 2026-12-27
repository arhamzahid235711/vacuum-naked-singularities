module

public import Vacuum.Cap.TrackDrift

/-! Passage to the limit of every filtered angular and conormal square used by the comparison. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology

namespace Track

open Complex

variable {k m n : ℕ} {G : ℕ → Scalar} {g : Scalar} {y : ℕ → Vec} {x : Vec}

theorem filtered (h : Track k y x G g) (hy : Tendsto y atTop (𝓝 x))
    (w : List Slot) (hw : m + w.length ≤ k) :
    Track m y x (fun j => iter w (G j)) (iter w g) := by
  induction w generalizing m with
  | nil => exact h.reduce (by simpa using hw)
  | cons i w ih =>
    have hf := ih (m:=m+1) (by simp only [List.length_cons] at hw; omega)
    exact hf.moving (fixed hy (conormal_reg i m x))

theorem square (h : Track k y x G g) (hy : Tendsto y atTop (𝓝 x))
    (w : List Slot) (hw : w.length ≤ k) :
    Tendsto (fun j => normSq (iter w (G j) (y j))) atTop (𝓝 (normSq (iter w g x))) :=
  continuous_normSq.continuousAt.tendsto.comp
    (h.filtered hy w (m:=0) (by simpa using hw)).values

theorem squares (h : Track k y x G g) (hy : Tendsto y atTop (𝓝 x)) (hn : n ≤ k) :
    Tendsto (fun j => sumSq n (G j) (y j)) atTop (𝓝 (sumSq n g x)) := by
  apply tendsto_finsetSum
  exact fun w hw => h.square hy w (((mem_bundle n w).mp hw).trans hn)

end Track

namespace MovingFrame

variable {M : ℕ → Lorentz} {L : Lorentz} {E : ℕ → Tetrad} {A : Tetrad}
    {k : ℕ} {y : ℕ → Vec} {x : Vec}
    (h : MovingFrame M L E A k y x)

include h

variable {n : ℕ} (hx : x ∈ Calc.patch) (hu : x 0 ≠ 0) (hn : n ≤ k)
include hx hu hn

theorem geometry :
    Tendsto (fun j => geometrySum n (M j) (E j) (y j)) atTop
      (𝓝 (geometrySum n L A x)) := by
  unfold geometrySum Defect.velocitySum
  apply Tendsto.add
  · apply tendsto_finsetSum
    exact fun i _ => (h.drift hx hu i.1 i.2).cplx.squares h.near hn
  apply tendsto_finsetSum
  exact fun i _ => (h.weighted hx hu i).squares h.near hn

theorem extreme :
    Tendsto (fun j => Calc.extreme n (W (M j) (E j)) (y j)) atTop
      (𝓝 (Calc.extreme n (W L A) x)) :=
  ((mag_reg (n:=0) (4/3) hx hu).continuousAt.tendsto.comp h.near).mul
    ((h.weyl 0).squares h.near hn)

theorem light :
    Tendsto (fun j => weightedLow n (W (M j) (E j)) (y j)) atTop
      (𝓝 (weightedLow n (W L A) x)) := by
  apply ((mag_reg (n:=0) (1/3) hx hu).continuousAt.tendsto.comp h.near).mul
  apply tendsto_finsetSum
  exact fun i _ => (h.weyl i.succ).squares h.near hn

theorem curvature :
    Tendsto (fun j => curvatureSum n (W (M j) (E j)) (y j)) atTop
      (𝓝 (curvatureSum n (W L A) x)) := by
  apply tendsto_finsetSum
  intro w hw
  have hw' (i : Fin 5) := (h.weyl i).square h.near w (((mem_bundle n w).mp hw).trans hn)
  have hp := (mag_reg (n:=0) (4/3) hx hu).continuousAt.tendsto.comp h.near
  have hs := (mag_reg (n:=0) (-(1/2)) hx hu).continuousAt.tendsto.comp h.near
  exact ((hp.mul (hw' 0)).add (hw' 1)).add
    (hs.mul (((hw' 2).add (hw' 3)).add (hw' 4)))

end MovingFrame
end Vacuum.Cap
