module

public import Vacuum.Geometry.SphericalLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
Exact equivalence of the seven model generators and the four conormal
directions. All recovered coefficients are smooth through u=0.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical

def basisMode : Fin 7 → Mode :=
  ![⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩,
    ⟨0,⟨1,0,0⟩,⟨0,0,0⟩⟩,⟨0,⟨0,1,0⟩,⟨0,0,0⟩⟩,⟨0,⟨0,0,1⟩,⟨0,0,0⟩⟩,
    ⟨0,⟨0,0,0⟩,⟨1,0,0⟩⟩,⟨0,⟨0,0,0⟩,⟨0,1,0⟩⟩,⟨0,⟨0,0,0⟩,⟨0,0,1⟩⟩]

def combine (x : Vec) (a : Fin 7 → ℝ) : Vec :=
  ∑ i, a i • (basisMode i).vector x

def radial (x : Vec) : Fin 7 → ℝ :=
  ![0,x 2/factor x,x 3/factor x,1/factor x-1,0,0,0]

def horizontal₁ (x : Vec) : Fin 7 → ℝ :=
  ![0,0,0,0,x 2*x 3/(factor x)^2,(x 3^2-factor x)/(factor x)^2,x 3/(factor x)^2]

def horizontal₂ (x : Vec) : Fin 7 → ℝ :=
  ![0,0,0,0,(factor x-x 2^2)/(factor x)^2,-x 2*x 3/(factor x)^2,-x 2/(factor x)^2]

def decomposition (x : Vec) : Slot → Fin 7 → ℝ :=
  ![(1/2:ℝ) • (Pi.single 0 1 - radial x),
    (1/(2*x 1)) • (Pi.single 0 1 + radial x),horizontal₁ x,horizontal₂ x]

def conormal (i : Slot) (x : Vec) := if i=0 then x 0 • axis 0 else axis i

theorem combine_scale (x : Vec) :
    combine x (Pi.single 0 1) = x 0 • axis 0 + x 1 • axis 1 := by
  funext i
  fin_cases i <;> simp [combine,Finset.sum_apply,Fin.sum_univ_succ,Pi.single_apply,basisMode,Mode.vector,Direction.harmonic,Direction.numerator,
    Direction.grad₁,Direction.grad₂]

theorem combine_radial (x : Vec) :
    combine x (radial x) = -x 0 • axis 0 + x 1 • axis 1 := by
  have hf := (factor_pos x).ne'
  funext i
  fin_cases i <;> simp [combine,Finset.sum_apply,Fin.sum_univ_succ,radial,basisMode,Mode.vector,
    Direction.harmonic,Direction.numerator,Direction.grad₁,Direction.grad₂] <;>
    field_simp <;> unfold factor <;> ring

theorem combine_horizontal₁ (x : Vec) :
    combine x (horizontal₁ x) = axis 2 := by
  have hf := (factor_pos x).ne'
  funext i
  fin_cases i <;> simp [combine,Finset.sum_apply,Fin.sum_univ_succ,horizontal₁,basisMode,
    Mode.vector,Direction.harmonic,Direction.numerator,Direction.grad₁,Direction.grad₂] <;>
    field_simp <;> unfold factor <;> ring

theorem combine_horizontal₂ (x : Vec) :
    combine x (horizontal₂ x) = axis 3 := by
  have hf := (factor_pos x).ne'
  funext i
  fin_cases i <;> simp [combine,Finset.sum_apply,Fin.sum_univ_succ,horizontal₂,basisMode,
    Mode.vector,Direction.harmonic,Direction.numerator,Direction.grad₁,Direction.grad₂] <;>
    field_simp <;> unfold factor <;> ring

theorem combine_smul (x : Vec) (a : Fin 7 → ℝ) (r : ℝ) :
    combine x (r • a) = r • combine x a := by
  simp only [combine,Pi.smul_apply,Finset.smul_sum,smul_eq_mul,mul_smul]

theorem combine_add (x : Vec) (a b : Fin 7 → ℝ) :
    combine x (a+b) = combine x a + combine x b := by
  simp [combine,add_smul,Finset.sum_add_distrib]

theorem combine_sub (x : Vec) (a b : Fin 7 → ℝ) :
    combine x (a-b) = combine x a - combine x b := by
  simp [combine,sub_smul,Finset.sum_sub_distrib]

theorem combination {x : Vec} (hx : x 1 ≠ 0) (i : Slot) :
    combine x (decomposition x i) = conormal i x := by
  fin_cases i
  · change combine x ((1/2:ℝ) • (Pi.single 0 1 - radial x)) = x 0 • axis 0
    rw [combine_smul,combine_sub,combine_scale,combine_radial]
    funext j
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    ring
  · change combine x ((1/(2*x 1)) • (Pi.single 0 1 + radial x)) = axis 1
    rw [combine_smul,combine_add,combine_scale,combine_radial]
    funext j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp
    ring
  · exact combine_horizontal₁ x
  · exact combine_horizontal₂ x

theorem decomposition_regular {x : Vec} (hx : x 1 ≠ 0)
    (n : WithTop ℕ∞) (i : Slot) (j : Fin 7) :
    ContDiffAt ℝ n (fun y => decomposition y i j) x := by
  have hf : ContDiffAt ℝ n factor x := by unfold factor; fun_prop
  have hf₀ := (factor_pos x).ne'
  have hf₂ := pow_ne_zero 2 hf₀
  have hv := mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hx
  fin_cases i <;> fin_cases j <;>
    simp [decomposition,radial,horizontal₁,horizontal₂] <;>
    fun_prop (disch := first | assumption | positivity)

theorem generate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : Vec} (hx : x 1 ≠ 0) (i : Slot) (f : Vec → V) :
    D (conormal i x) f x =
      ∑ j, decomposition x i j • D ((basisMode j).vector x) f x := by
  rw [← combination hx i]
  simp only [combine,D,map_sum,map_smul]

end Vacuum.Geometry.Spin.Spherical
