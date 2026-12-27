module

public import Vacuum.Geometry.WedgeFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Oriented density and sign of the physical boundary integrals.
The closed triangular time pieces meet at the characteristic
front. The presentation retains all angular side terms.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set MeasureTheory Shell

abbrev FacePoint := Fin 3 → ℝ

def faceSet (a b : Vec) (i : Fin 4) := Icc (a ∘ i.succAbove) (b ∘ i.succAbove)

def liftFace (i : Fin 4) (t : ℝ) (y : FacePoint) : Vec :=
  i.insertNth (α:=fun _ => ℝ) t y

variable {r : Wedge} {M : Lorentz} {E : Tetrad}
    {a b x : Vec} {t ε : ℝ} {n : ℕ}

theorem strip_face {i : Fin 4} (ht : t ∈ Icc (a i) (b i))
    {y : FacePoint} (hy : y ∈ faceSet a b i) :
    r.map (liftFace i t y) ∈ r.strip a b :=
  mem_image_of_mem _ (Fin.insertNth_mem_Icc.mpr ⟨ht,hy⟩)

theorem optical_face (r : Wedge) (X : Vec → Vec) (M : Lorentz) (a b : Vec) (t : ℝ) :
    r.face M X a b 0 t =
      ∫ y in faceSet a b 0, let x := r.map (liftFace 0 t y)
        M.volumeDensity x * sloped (t*r.slope) (X x) := by
  unfold Wedge.face
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  simp only [Wedge.piola_zero,Lorentz.densitize,liftFace,Fin.insertNth_apply_same,
    Pi.smul_apply,smul_eq_mul,sloped_apply]
  ring

theorem time_upper (X : Vec → Vec) (M : Lorentz) (a b : Vec) (t : ℝ) :
    (Wedge.time t).face M X a b 0 1 =
      ∫ y in faceSet a b 0, let x := (Wedge.time t).map (liftFace 0 1 y)
        M.volumeDensity x * time (X x) := by
  rw [optical_face]
  refine setIntegral_congr_fun measurableSet_Icc fun _ _ => ?_
  have he (Y : Vec) : sloped (1 * (Wedge.time t).slope) Y = time Y := by
    change Y 0 - 1 * (-1) * Y 1 = Y 0 + Y 1
    ring
  simp only [he]

theorem time_lower (X : Vec → Vec) (M : Lorentz) (a b : Vec) (t : ℝ) :
    (Wedge.before t).face M X a b 0 (-1) =
      ∫ y in faceSet a b 0, let x := (Wedge.before t).map (liftFace 0 (-1) y)
        M.volumeDensity x * time (X x) := by
  rw [optical_face]
  refine setIntegral_congr_fun measurableSet_Icc fun _ _ => ?_
  have he (Y : Vec) : sloped (-1 * (Wedge.before t).slope) Y = time Y := by
    change Y 0 - -1 * 1 * Y 1 = Y 0 + Y 1
    ring
  simp only [he]

theorem time_level (t : ℝ) (y : FacePoint) :
    time ((Wedge.time t).map (liftFace 0 1 y)) = t ∧
    time ((Wedge.before t).map (liftFace 0 (-1) y)) = t := by
  have he (Y : Vec) : time Y = Y 0 + Y 1 := rfl
  simp [he,Wedge.time,Wedge.before,Wedge.map_zero,Wedge.map_one,Wedge.width,liftFace]

theorem null_face (r : Wedge) (X : Vec → Vec) (M : Lorentz) (a b : Vec) (t : ℝ) :
    r.face M X a b 1 t =
      ∫ y in faceSet a b 1, let x := r.map (liftFace 1 t y)
        (r.base+r.slope*t) * (M.volumeDensity x * X x 1) := by
  unfold Wedge.face
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  change r.width (liftFace 1 t y) * (M.volumeDensity _ * X _ 1) = _
  simp only [Wedge.width,liftFace,Fin.insertNth_apply_same]

theorem null_face_nonneg (h : SmoothPiece M E n (r.strip a b))
    (ht : t ∈ Icc (a 1) (b 1)) (hp : 0 ≤ r.base+r.slope*t) (C : Cutoff) :
    0 ≤ r.face M (hierarchy n C M E) a b 1 t := by
  rw [null_face]
  refine setIntegral_nonneg measurableSet_Icc fun y hy => ?_
  have hx := strip_face (r:=r) ht hy
  exact mul_nonneg hp (mul_nonneg (M.volume_pos (h.domain hx)).le
    (v_mass (h.chart _ hx) n C).1)

theorem face_away (p : ℝ) : ∀ᵐ y : FacePoint, y 0 ≠ p := by
  rw [volume_pi]
  exact Measure.ae_eval_ne _ _ _

theorem face_off (hr : r.Range a b) (ht : t ≠ 0) :
    ∀ᵐ y ∂volume.restrict (faceSet a b 0), (r.map (liftFace 0 t y)) 0 ≠ 0 := by
  filter_upwards [ae_restrict_mem (show MeasurableSet (faceSet a b 0) from measurableSet_Icc),
    ae_restrict_of_ae (face_away (a 1)),ae_restrict_of_ae (face_away (b 1))]
    with y hy ha hb
  have hl : y 0 ∈ Ioo (a 1) (b 1) :=
    ⟨lt_of_le_of_ne (hy.1 0) ha.symm,lt_of_le_of_ne (hy.2 0) hb⟩
  have hv : liftFace 0 t y 1 = y 0 := Fin.insertNth_apply_succAbove (0:Fin 4) t
    (α:=fun _ => ℝ) y 0
  rw [Wedge.map_zero,Wedge.width,hv]
  simp only [liftFace,Fin.insertNth_apply_same]
  exact mul_ne_zero ht (hr.positive _ hl).ne'

theorem spacelike_face_nonneg (hr : r.Range a b) (h : SmoothPiece M E n (r.strip a b))
    (ht : t ∈ Icc (a 0) (b 0)) (hs : t*r.slope ∈ Icc (-1:ℝ) (-(1/2)))
    (he : ε ≤ 1/16) (C : Cutoff)
    (hb : ∀ y ∈ faceSet a b 0,
      let x := r.map (liftFace 0 t y)
      x 0 ≠ 0 → ClassicalAt M E n x ∧ GeometrySmall (low n) M E x ε) :
    0 ≤ r.face M (hierarchy n C M E) a b 0 t := by
  rw [optical_face]
  have ht' : t ≠ 0 := by
    intro heq
    have hh := hs.2
    rw [heq,zero_mul] at hh
    norm_num at hh
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (faceSet a b 0) from measurableSet_Icc),
    face_off hr ht'] with y hy ho
  have hx := strip_face (r:=r) ht hy
  have hm := v_mass (h.chart _ hx) n C
  exact mul_nonneg (M.volume_pos (h.domain hx)).le <|
    (mul_nonneg (by norm_num) (hm.1.trans hm.2)).trans
      (collar_mass (hb _ hy ho).1 (hb _ hy ho).2 he C hs)

end Vacuum.Geometry.Spin.Spherical.Calc
