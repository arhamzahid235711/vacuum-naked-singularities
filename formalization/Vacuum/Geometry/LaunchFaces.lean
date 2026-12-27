module

public import Vacuum.Geometry.LaunchCover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite measure of the incoming and spacelike launch faces, and
the true weighted surface integrals. The larger angular windows
are controlled by the two unit-square launches. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M N : Lorentz} {E F : Tetrad} {f g : Vec → ℝ} {z w : Slopes}
  {n : ℕ} {e c A a b t : ℝ} {i : Slot} {x : Vec}

def faceDomain (a b : ℝ) (i : Slot) := faceSet (Round.base a) (top b) i

def facePoint (i : Slot) (t : ℝ) := Wedge.ratio.map ∘ liftFace i t

def faceValue (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (τ : Covec) (x : Vec) :=
  M.volumeDensity x * τ (localize (hierarchy n C M E) x)

def faceIntegral (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (τ : Covec)
    (a b : ℝ) (i : Slot) (t : ℝ) :=
  ∫ y in faceDomain a b i, faceValue n C M E τ (facePoint i t y)

theorem lift_cont (i : Slot) (t : ℝ) : Continuous (liftFace i t) := by
  apply continuous_pi
  rw [Fin.forall_iff_succAbove i]
  simp only [liftFace,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨continuous_const,fun j => continuous_apply j⟩

theorem face_mem (ht : t ∈ Icc (Round.base a i) (top b i))
    {y : FacePoint} (hy : y ∈ faceDomain a b i) : facePoint i t y ∈ window a b :=
  strip_face ht hy

theorem face_compact (a b : ℝ) (i : Slot) : IsCompact (faceDomain a b i) := isCompact_Icc

theorem face_finite (h : SmoothPiece M E n (window a b))
    (ht : t ∈ Icc (Round.base a i) (top b i)) (C : Cutoff) (τ : Covec) :
    IntegrableOn (faceValue n C M E τ ∘ facePoint i t) (faceDomain a b i) := by
  have hm := M.volumeContinuous h.domain
  have hf := τ.continuous.comp_continuousOn
    (partition_continuous.continuousOn.smul (h.hierarchy_cont C))
  exact ((hm.mul hf).comp (Wedge.ratio.map_cont.comp (lift_cont i t)).continuousOn
    (fun _ hy => face_mem ht hy)).integrableOn_compact (face_compact ..)

def surfaceArea := volume.real (Icc (fun _ : Fin 3 => (-2:ℝ)) (fun _ => 2))

theorem area_nonneg : 0 ≤ surfaceArea := measureReal_nonneg

theorem area_upper (ha : -1 ≤ a) (hb : b ≤ 1/3) (i : Slot) :
    volume.real (faceDomain a b i) ≤ surfaceArea := by
  apply measureReal_mono _ isCompact_Icc.measure_lt_top.ne
  apply Icc_subset_Icc
  · intro j
    change -2 ≤ Round.base a (i.succAbove j)
    generalize i.succAbove j = k
    fin_cases k <;> simp [Round.base] <;> linarith
  intro j
  change top b (i.succAbove j) ≤ 2
  generalize i.succAbove j = k
  fin_cases k <;> simp [top]
  linarith

theorem face_bound (h : SmoothPiece M E n (window a b))
    (ht : t ∈ Icc (Round.base a i) (top b i)) (ha : -1 ≤ a) (hb : b ≤ 1/3)
    (C : Cutoff) (τ : Covec) (hA : 0 ≤ A)
    (hf : ∀ᵐ y ∂volume.restrict (faceDomain a b i),
      faceValue n C M E τ (facePoint i t y) ≤ A) :
    faceIntegral n C M E τ a b i t ≤ surfaceArea * A := by
  apply (integral_mono_ae (face_finite h ht C τ)
    (integrableOn_const (C:=A) (face_compact a b i).measure_lt_top.ne) hf).trans
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (area_upper ha hb i) hA

theorem face_null (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a b t : ℝ) :
    Wedge.ratio.face M (localize (hierarchy n C M E)) (Round.base a) (top b) 1 t =
      t * faceIntegral n C M E (coord 1) a b 1 t := by
  rw [null_face,faceIntegral,← integral_const_mul]
  simp only [Wedge.ratio,zero_add,one_mul]
  rfl

theorem face_ratio (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (a b t : ℝ) :
    Wedge.ratio.face M (localize (hierarchy n C M E)) (Round.base a) (top b) 0 t =
      faceIntegral n C M E (sloped t) a b 0 t := by
  rw [optical_face,show t*Wedge.ratio.slope=t from mul_one t]
  rfl

theorem null_away (ht : 0 < t) :
    ∀ᵐ y : FacePoint, facePoint 1 t y 0 ≠ 0 := by
  filter_upwards [face_away 0] with y hy
  rw [facePoint,Function.comp_apply,Wedge.map_zero,RatioBand.width]
  change y 0 * t ≠ 0
  exact mul_ne_zero hy ht.ne'

end Vacuum.Geometry.Spin.Spherical.Launch
