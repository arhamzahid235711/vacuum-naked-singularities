module

public import Vacuum.Geometry.JetFrame
import Mathlib.Tactic.Ring

/-! Quantitative first Cartan identity at the launch. The metric inverse
never has to be differentiated. The Koszul formula uses the actual
orthonormal tetrad and its first ordinary derivatives. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex
open scoped Topology ContDiff

variable {P : Type*} {s : Table P} {m n : ℕ}
  {f g : P → Vec → ℝ} {X Y : P → Vec → Vec}

theorem RClose.along (h : RClose s (m+1) f g)
    (k : ∀ i, RClose s m (fun p x => X p x i) (fun p x => Y p x i)) :
    RClose s m (fun p x => D (X p x) (f p) x) (fun p x => D (Y p x) (g p) x) := by
  have hh := RClose.sum Finset.univ
    (a:=fun i p x => D (axis i) (f p) x * X p x i)
    (b:=fun i p x => D (axis i) (g p) x * Y p x i)
    (fun i _ => (h.der i).mul (k i))
  apply RClose.congr hh <;> intro p <;> apply Eventually.of_forall <;> intro x
  · exact (Lorentz.sum_diagonal (fderiv ℝ (f p) x) (X p x)).symm
  exact (Lorentz.sum_diagonal (fderiv ℝ (g p) x) (Y p x)).symm

private theorem pair_eq (b : Vec →L[ℝ] Vec →L[ℝ] ℝ) (v w : Vec) :
    b v w = ∑ i, ∑ j, b (axis i) (axis j) * w j * v i := by
  simp only [← Finset.sum_mul,Lorentz.sum_diagonal]
  have he := congrArg (fun a => b a w) (vec_expand v)
  simpa [map_sum,mul_comm] using he.symm

namespace Trial

theorem vector (hm : m+1 ≤ n) (i j a : Slot) :
    RClose (base n) m (fun p x => D (p.E i x) (p.E j) x a)
      (fun _ x => D (field i x) (field j) x a) := by
  have hh := RClose.along (X:=fun p : Trial n => p.E i) (Y:=fun _ => field i)
    ((frame n j a).of_le hm) (fun k => (frame n i k).of_le (by omega))
  apply RClose.congr hh
  · intro p
    filter_upwards [p.optical.optical_near] with x hx
    exact Lie.D_pi _ (hx.diff j) a
  intro p
  filter_upwards [region_open.eventually_mem p.inside] with x hx
  exact Lie.D_pi _ ((Spherical.frame hx).diff j) a

theorem bracket (hm : m+1 ≤ n) (i j a : Slot) :
    RClose (base n) m (fun p x => br (p.E i) (p.E j) x a)
      (fun _ x => br (field i) (field j) x a) :=
  (vector hm i j a).sub (vector hm j i a)

private theorem structure_formula (M : Lorentz) (E : Tetrad) (x : Vec) (i j k : Slot) :
    structureCoeff M E x i j k =
      ∑ a, ∑ b, M.g x (axis a) (axis b) * E k x b * br (E i) (E j) x a :=
  pair_eq _ _ _

theorem structure_coeff (hm : m+1 ≤ n) (i j k : Slot) :
    RClose (base n) m (fun p x => structureCoeff p.M p.E x i j k)
      (fun _ x => structureCoeff spacetime field x i j k) := by
  simp only [structure_formula]
  apply RClose.sum
  intro a _
  apply RClose.sum
  intro b _
  have hw : m ≤ n := by omega
  exact (((metric n a b).of_le hw).mul ((frame n k b).of_le hw)).mul (bracket hm i j a)

theorem rotation (hm : m+1 ≤ n) (i j k : Slot) :
    RClose (base n) m (fun p => rot p.M p.E i j k)
      (fun _ => rot spacetime field i j k) := by
  have hh := (((structure_coeff hm i j k).sub (structure_coeff hm j k i)).add
    (structure_coeff hm k i j)).mul (RClose.const _ _ (2⁻¹))
  apply RClose.congr hh
  · intro p
    filter_upwards [p.optical.optical_near] with x hx
    exact (hx.koszul i j k).trans (div_eq_mul_inv ..)
  intro p
  filter_upwards [region_open.eventually_mem p.inside] with x hx
  exact ((Spherical.frame hx).koszul i j k).trans (div_eq_mul_inv ..)

end Trial
end Vacuum.Geometry.Spin.Spherical.Launch
