module

public import Vacuum.Geometry.FrameScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The front seam hypotheses follow from the actual metric and
frame in the dilated optical coordinates. Normalized affine clocks
are doubled, with the stereographic coordinates fixed. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

def dilate (r : ℝ) : Vec →L[ℝ] Vec where
  toFun x := place (r*x 0) (r*x 1) (angles x)
  map_add' x y := by
    ext i; fin_cases i <;> simp [place,mul_add]
  map_smul' a x := by
    ext i; fin_cases i <;> simp [place] <;> ring
  cont := by unfold place; fun_prop

@[simp] theorem dilate_place (r u v : ℝ) (z : Point) :
    dilate r (place u v z) = place (r*u) (r*v) z := by
  change place _ _ (angles (place u v z)) = _
  rw [angle_place]
  rfl

@[simp] theorem dilate_one (z : Point) : dilate 2 (place 0 1 z) = place 0 2 z := by
  rw [dilate_place,mul_zero,mul_one]

def Linked {n : ℕ} (q r : Piece n) :=
  ∀ z, ScaleMatch 2 r.M q.M r.E q.E (dilate 2) (place 0 1 z)

variable {n : ℕ} {q r : Piece n}

theorem Linked.weights (h : Linked q r) (z : Point) :
    expansion r.M r.E (place 0 1 z) = 2 * expansion q.M q.E (place 0 2 z) ∧
    shear r.M r.E (place 0 1 z) = 2 * shear q.M q.E (place 0 2 z) ∧
    gradient r.M r.E (place 0 1 z) = 2^2 * gradient q.M q.E (place 0 2 z) := by
  have he := (r.gauge.regular 1 (by constructor <;> norm_num) z).toFrameTwo
  have hf : FrameTwo q.M q.E (dilate 2 (place 0 1 z)) := by
    rw [dilate_one]
    exact (q.gauge.regular 2 (by constructor <;> norm_num) z).toFrameTwo
  have ht := (h z).theta he.toFrameAt hf.toFrameAt
  have hs := (h z).rotation he.toFrameAt hf.toFrameAt
  have hh := (h z).compensated_scale he hf
  rw [dilate_one] at ht
  simp only [dilate_one] at hs hh
  refine ⟨?_,?_,?_⟩
  · rw [expansion,expansion,ht,reciprocal,reciprocal]
    simp only [show place 0 1 z 1 = 1 by rfl,show place 0 2 z 1 = 2 by rfl]
    push_cast; ring
  · apply Complex.ext <;> simp [shear,shapeShear,hs,mul_re,mul_im] <;> ring
  · apply Complex.ext <;> simp [gradient,hh,sq,mul_re,mul_im]

theorem Linked.expansion_seam (h : Linked q r) :
    Seam 1 (expansion q.M q.E) (expansion r.M r.E) :=
  fun z => by rw [pow_one]; exact (h.weights z).1

theorem Linked.shear_seam (h : Linked q r) :
    Seam 1 (shear q.M q.E) (shear r.M r.E) :=
  fun z => by rw [pow_one]; exact (h.weights z).2.1

theorem Linked.gradient_seam (h : Linked q r) :
    Seam 2 (gradient q.M q.E) (gradient r.M r.E) :=
  fun z => (h.weights z).2.2

end Vacuum.Geometry.Spin.Spherical.Round.Front
