module

public import Vacuum.Geometry.RoundHodge
public import Vacuum.Geometry.ShapeCodazzi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Pulling the angular differential operators back to a fixed optical
cut. The model divergence includes the zeroth-order comparison
rotation. The mixed scalar combines the ordinary trace and the
antisymmetric part of the outgoing second fundamental form.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Complex
open scoped ComplexConjugate

def inject (z : Point) : Vec := place 0 0 z

def injection : Point →L[ℝ] Vec where
  toFun := inject
  map_add' := by
    intro y z
    funext i
    fin_cases i <;> simp [inject,place]
  map_smul' := by
    intro t y
    funext i
    fin_cases i <;> simp [inject,place]
  cont := by unfold inject place; fun_prop

def polarSpin (x : Vec) : ℂ := ⟨(polar x).q,(polar x).p⟩

def modelDiv (f : Vec → ℂ) (x : Vec) := barMD field x f + 2 * polarSpin x * f x

def raiseScalar (f : Section) (z : Point) :=
  weight z * (D (dir 0) f z + I * D (dir 1) f z)

variable {u v : ℝ} {z : Point} {f : Vec → ℂ}

theorem place_deriv (u v : ℝ) (z : Point) :
    HasFDerivAt (place u v) injection z := by
  have he : place u v = fun y => place u v 0 + injection y := by
    funext y i
    fin_cases i <;> simp [place]; all_goals rfl
  rw [he]
  exact injection.hasFDerivAt.const_add _

theorem place_d (u v : ℝ) (z a : Point) : D a (place u v) z = inject a :=
  DFunLike.congr_fun (place_deriv u v z).fderiv a

theorem d_angled (hf : DifferentiableAt ℝ f (place u v z)) :
    D (dir 0) (f ∘ place u v) z = D (axis 2) f (place u v z) ∧
    D (dir 1) (f ∘ place u v) z = D (axis 3) f (place u v z) := by
  have he : inject (dir 0) = axis 2 ∧ inject (dir 1) = axis 3 := by
    constructor <;> funext i <;> fin_cases i <;> rfl
  rw [D_comp _ hf (place_deriv _ _ _).differentiableAt,
    D_comp _ hf (place_deriv _ _ _).differentiableAt,place_d,place_d,he.1,he.2]
  exact ⟨rfl,rfl⟩

theorem model_lower (hx : place u v z ∈ region) (hf : DifferentiableAt ℝ f (place u v z)) :
    lower 2 (f ∘ place u v) z = ↑(radius (place u v z)) * modelDiv f (place u v z) := by
  obtain ⟨he,hp,hq⟩ := chart_spin u v z
  have hr : radius (place u v z) * speed (place u v z) = weight z :=
    (radius_speed hx).trans he
  have ht (i : Slot) :
      D (speed (place u v z) • axis i) f (place u v z) =
        ↑(speed (place u v z)) * D (axis i) f (place u v z) := by
    simp [D,real_smul]
  have ha : polarSpin (place u v z) =
      ↑((polar (place u v z)).q) + I * ↑((polar (place u v z)).p) := by
    apply Complex.ext <;> simp [polarSpin]
  rw [lower,cov,cov,(d_angled hf).1,(d_angled hf).2,modelDiv,ha,← hp,← hq,← hr]
  simp only [Function.comp_apply,barMD,field,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,twist,ofReal_mul,ofReal_ofNat]
  ring_nf
  simp [I_sq,ht]
  ring

theorem model_raise (hx : place u v z ∈ region) (hf : DifferentiableAt ℝ f (place u v z)) :
    raiseScalar (f ∘ place u v) z = ↑(radius (place u v z)) * mD field (place u v z) f := by
  have hr : radius (place u v z) * speed (place u v z) = weight z :=
    (radius_speed hx).trans (chart_spin u v z).1
  rw [raiseScalar,(d_angled hf).1,(d_angled hf).2,← hr]
  simp [mD,field,D,real_smul]
  ring

end Vacuum.Geometry.Spin.Spherical.Round
