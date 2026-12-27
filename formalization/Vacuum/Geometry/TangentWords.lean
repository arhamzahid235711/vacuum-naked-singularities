module

public import Vacuum.Geometry.FrontCoercive
import Mathlib.Tactic.FinCases

/-!
Ordinary v and angular derivatives of the pullback to the front.
All words containing u∂ᵤ vanish there. Consequently the full
conormal square sum on that face is exactly the ordinary coordinate
Sobolev square sum of the restricted fields.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Filter Complex
open scoped Topology

def planeMap : Three →L[ℝ] Vec where
  toFun := plane
  map_add' := by
    intro y z
    funext i
    fin_cases i <;> simp [plane,Fin.insertNth] <;> rfl
  map_smul' := by
    intro t y
    funext i
    fin_cases i <;> simp [plane,Fin.insertNth] <;> rfl
  cont := plane_cont

def tangent : List (Fin 3) → (Three → ℂ) → Three → ℂ
  | [], f => f
  | i::I, f => D (Pi.single i 1) (tangent I f)

def faceBundle : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun i => (faceBundle n).image (i :: ·))

def faceSum (n : ℕ) (g : Three → ℂ) (y : Three) :=
  ∑ I ∈ faceBundle n, normSq (tangent I g y)

theorem mem_faceBundle (n : ℕ) (I : List (Fin 3)) :
    I ∈ faceBundle n ↔ I.length ≤ n := by
  induction n generalizing I with
  | zero => simp [faceBundle]
  | succ n ih =>
    cases I with
    | nil => simp [faceBundle]
    | cons i I => simp [faceBundle,ih]

theorem D_plane (i : Fin 3) (y : Three) :
    D (Pi.single i 1) plane y = axis (Fin.succ i) := by
  change D _ planeMap y = _
  rw [D,ContinuousLinearMap.fderiv]
  change plane (Pi.single i 1) = _
  funext j
  fin_cases i <;> fin_cases j <;> rfl

variable {n : ℕ} {y : Three} {f : Scalar}

theorem tangent_eq (I : List (Fin 3)) (hf : ContDiffAt ℝ n f (plane y)) (hi : I.length ≤ n) :
    tangent I (f ∘ plane) y = iter (I.map Fin.succ) f (plane y) := by
  induction I generalizing y with
  | nil => rfl
  | cons i I ih =>
    have ht : I.length < n := hi
    have he : tangent I (f ∘ plane) =ᶠ[𝓝 y] iter (I.map Fin.succ) f ∘ plane := by
      filter_upwards [plane_cont.continuousAt.eventually (hf.eventually (Inputs.finite _))]
        with z hz
      exact ih hz ht.le
    have hp : DifferentiableAt ℝ plane y := planeMap.differentiableAt
    have hd := iter_diff (I.map Fin.succ) hf (by simpa using ht)
    rw [tangent,D_congr he,D_comp _ hd hp,D_plane,List.map_cons,iter,du]
    simp [conormal]

theorem tangent_zero (I : List Slot) (hf : ContDiffAt ℝ n f (plane y))
    (hi : I.length ≤ n) (hm : 0 ∈ I) : iter I f (plane y) = 0 := by
  induction I generalizing y with
  | nil => simp at hm
  | cons i I ih =>
    have ht : I.length < n := hi
    rcases List.mem_cons.mp hm with rfl|hm
    · simp [iter,du,conormal,plane_zero,D]
    · have he : ∀ᶠ x in 𝓝 (plane y), x 0 = 0 → iter I f x = 0 := by
        filter_upwards [hf.eventually (Inputs.finite _)] with x hx h
        let z : Three := x ∘ (0 : Fin 4).succAbove
        have hz : plane z = x := by
          unfold plane z
          rw [← h]
          funext j
          fin_cases j <;> rfl
        rw [← hz] at hx ⊢
        exact ih hx ht.le hm
      have hv : conormal i (plane y) 0 = 0 := by
        by_cases hj : i = 0 <;> simp [conormal,hj,plane_zero,Ne.symm]
      exact (D_front_congr (plane_zero y) hv (iter_diff I hf ht)
        (differentiableAt_const 0) he).trans (D_const ..)

end Vacuum.Geometry.Spin.Spherical.Calc
