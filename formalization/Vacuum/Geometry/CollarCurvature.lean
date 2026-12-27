module

public import Vacuum.Geometry.CollarTransform
import Mathlib.Tactic.FinCases

/-! Curvature of the shifted optical frame on the outer initial collar.
The only high cost is the first power of the squared shift budget.
The computation uses the spacetime Riemann tensor under an isometry. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M N : Lorentz} {E Y : Tetrad} {f : Vec → ℝ} {z : Slopes}
  {x : Vec} {n : ℕ}

theorem TiltedAt.curvature (h : TiltedAt M N E Y f z x) (hf : ContDiffAt ℝ 3 f x)
    (i j k l : Slot) :
    (fun y => components M E y i j k l) =ᶠ[𝓝 x] fun y =>
      N.rm (shiftMap f y) (liftedFrame Y f z i y) (liftedFrame Y f z j y)
        (liftedFrame Y f z k y) (liftedFrame Y f z l y) := by
  filter_upwards [h.iso.germ,h.frame,hf.eventually (by simp)] with y hy he hd
  have hm : ContDiffAt ℝ 3 (shiftMap f) y :=
    contDiffAt_id.add (hd.smul contDiffAt_const)
  have ht := hy.lowered_curvature hm (E i y) (E j y) (E k y) (E l y)
  simp only [he] at ht
  exact ht.symm

namespace CollarPoint

theorem contract (L : CollarPoint n → Vec → Vec → ℝ)
    (hadd : ∀ p x u v, L p x (u+v) = L p x u + L p x v)
    (hsmul : ∀ p x (c : ℝ) u, L p x (c • u) = c * L p x u)
    (h : ∀ a, RTame (ledger n) true (fun p x => L p x (p.Y a (shiftMap p.f x))))
    (i : Slot) :
    RTame (ledger n) true (fun p x => L p x (liftedFrame p.Y p.f p.z i x)) := by
  have hh := RTame.sum Finset.univ
    (a:=fun a (p : CollarPoint n) x => mix p.z i a x * L p x (p.Y a (shiftMap p.f x)))
    (fun a _ => (mix_bound n i a).mul (h a))
  apply RTame.congr hh
  intro p
  apply Eventually.of_forall
  intro x
  unfold liftedFrame
  simp only [Fin.sum_univ_four,hadd,hsmul]

theorem curvature (hn : 1 ≤ n) (i j k l : Slot) :
    RTame (ledger n) true (fun p x => components p.M p.E x i j k l) := by
  have hr : ∀ p : CollarPoint n, ContDiffAt ℝ 3 p.f p.x :=
    fun p => p.tilt.shift.of_le (by norm_cast; omega)
  refine RTame.congr (F:=fun (p : CollarPoint n) x =>
    p.N.rm (shiftMap p.f x) (liftedFrame p.Y p.f p.z i x) (liftedFrame p.Y p.f p.z j x)
      (liftedFrame p.Y p.f p.z k x) (liftedFrame p.Y p.f p.z l x)) ?_
    (fun p => p.overlap.curvature (hr p) i j k l)
  apply contract (fun p x v =>
    p.N.rm (shiftMap p.f x) v (liftedFrame p.Y p.f p.z j x)
      (liftedFrame p.Y p.f p.z k x) (liftedFrame p.Y p.f p.z l x)) _ _ _ i
  · intro p x a b; simp [Lorentz.rm,Lorentz.R_add_left]
  · intro p x c a; simp [Lorentz.rm,Lorentz.R_smul_left]
  intro a
  apply contract (fun p x v =>
    p.N.rm (shiftMap p.f x) (p.Y a (shiftMap p.f x)) v
      (liftedFrame p.Y p.f p.z k x) (liftedFrame p.Y p.f p.z l x)) _ _ _ j
  · intro p x u v; simp [Lorentz.rm,Lorentz.R_add_mid]
  · intro p x c u; simp [Lorentz.rm,Lorentz.R_smul_mid]
  intro b
  apply contract (fun p x v =>
    p.N.rm (shiftMap p.f x) (p.Y a (shiftMap p.f x)) (p.Y b (shiftMap p.f x))
      v (liftedFrame p.Y p.f p.z l x)) _ _ _ k
  · intro p x u v; simp [Lorentz.rm]
  · intro p x c u; simp [Lorentz.rm]
  intro c
  apply contract (fun p x v =>
    p.N.rm (shiftMap p.f x) (p.Y a (shiftMap p.f x)) (p.Y b (shiftMap p.f x))
      (p.Y c (shiftMap p.f x)) v) _ _ _ l
  · intro p x u v; simp [Lorentz.rm,Lorentz.R_add_right]
  · intro p x d u; simp [Lorentz.rm,Lorentz.R_smul_right]
  exact fun d => raw_curvature n a b c d

theorem weyl (hn : 1 ≤ n) (i : Fin 5) :
    Tame (ledger n) n 0 true (fun p x => W p.M p.E x i) := by
  have hh (a b : Blade) : RTame (ledger n) true
      (fun p x => blade (components p.M p.E x) a b) :=
    curvature hn _ _ _ _
  fin_cases i
  · exact (hh 1 1).complex (hh 1 2)
  · exact ((hh 0 1).div 2).complex ((hh 0 2).div 2)
  · exact ((hh 0 0).div 4).complex ((hh 0 5).div 2)
  · exact ((hh 0 3).neg.div 2).complex ((hh 0 4).div 2)
  exact (hh 3 3).complex (hh 3 4).neg

theorem total (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : CollarPoint n,
      squareSum n p.M p.E p.x ≤ A * (p.e^2 * (1+tiltSize n p.f p.z p.x)) := by
  choose A hA ha using fun i => (weyl hn i).price
  refine ⟨∑ i, A i,Finset.sum_nonneg (fun i _ => hA i),fun p => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => ha i p

end CollarPoint
end Vacuum.Geometry.Spin.Spherical.Launch
