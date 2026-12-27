module

public import Vacuum.Flow.Radial
public import Vacuum.Flow.Identify
public import Vacuum.Flow.Scale
public import Vacuum.Geometry.Vertex

/-!
# The screen at the vertex of a cone

The angular field is differentiated before the affine distance is
factored out. A constant launch point is required locally in each
angular chart. A varying angular frame is allowed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Flow.Optical
open Geometry
open Band (Profile)

variable {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b₀ : X → Fin 2 → X} {g : Vec → Bilinear} {G : ι → Vec → Bilinear}
    {p : ℝ × X → Vec} {P : ι → ℝ × X → Vec} {z : ℝ × X} {D T : Set (ℝ × X)}
    {K : Set X} {A : Set Vec} {n : ℕ}

def Jac (p : ℝ × X → Vec) (z : ℝ × X) : X →L[ℝ] Vec :=
  (fderiv ℝ p z).comp (ContinuousLinearMap.inr ℝ ℝ X)

def smallCut (g : Vec → Bilinear) (b₀ : X → Fin 2 → X)
    (p : ℝ × X → Vec) (z : ℝ × X) : Screen :=
  gram ((g (p z),quotientField (Jac p) z),b₀ z.2)

def vertexCut (g : Vec → Bilinear) (b₀ : X → Fin 2 → X)
    (p : ℝ × X → Vec) (z : ℝ × X) : Profile :=
  normalize (smallCut g b₀ p z,1)


theorem jac_central {x : X} (hd : DifferentiableAt ℝ p (0,x))
    (hc : ∀ᶠ y in 𝓝 x, p (0,y) = p (0,x)) : Jac p (0,x) = 0 := by
  have he : p ∘ ContinuousLinearMap.inr ℝ ℝ X =ᶠ[𝓝 x] fun _ => p (0,x) := hc
  exact (hd.hasFDerivAt.comp x (ContinuousLinearMap.inr ℝ ℝ X).hasFDerivAt).unique
    ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)

theorem vertex_value (g : Vec → Bilinear) (b₀ : X → Fin 2 → X) (p : ℝ × X → Vec) (x : X) :
    smallCut g b₀ p (0,x) =
      gram ((g (p (0,x)),fderiv ℝ (Jac p) (0,x) (1,0)),b₀ x) := by
  rw [smallCut,quotient_at_vertex]

theorem cut_rescale (g : Vec → Bilinear) (b₀ : X → Fin 2 → X)
    (h : z.1 • quotientField (Jac p) z = Jac p z) :
    cutOf g b₀ p z = z.1 ^ 2 • smallCut g b₀ p z := by
  ext i j
  change g (p z) (Jac p z (b₀ z.2 i)) (Jac p z (b₀ z.2 j)) =
    z.1 ^ 2 • (g (p z) (quotientField (Jac p) z (b₀ z.2 i))
      (quotientField (Jac p) z (b₀ z.2 j)))
  rw [← h]
  have hs (T : X →L[ℝ] Vec) (w : X) : (z.1 • T) w = z.1 • T w := rfl
  have ht (T : Vec →L[ℝ] ℝ) (w : Vec) : (z.1 • T) w = z.1 • T w := rfl
  simp only [hs,map_smul,ht,smul_smul,pow_two]


theorem normalize_small {s : ℝ} (hs : 0 < s) {A B : Screen} (he : A = s^2 • B) :
    normalize (B,1) = normalize (A,s) := by
  have h : (s^2)⁻¹ • A = B := by
    rw [he,inv_smul_smul₀ (pow_ne_zero 2 hs.ne')]
  have ha : area B = area A / s := by rw [← h,area_rescale _ hs]
  have hc : conformal B = conformal A := by
    unfold conformal
    rw [ha,← h,smul_smul,div_pow,inv_div,div_eq_mul_inv,mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'),one_mul]
  simp only [normalize,h,hc,ha,div_one,one_pow,inv_one,one_smul]

theorem vertex_physical (g : Vec → Bilinear) (b₀ : X → Fin 2 → X)
    (hs : Star D) (hz : z ∈ D) (h0 : 0 < z.1)
    (hd : ∀ w ∈ D, DifferentiableAt ℝ p w)
    (hv : ∀ᶠ y in 𝓝 z.2, p (0,y) = p (0,z.2))
    (hj : ∀ w ∈ D, DifferentiableAt ℝ (Jac p) w)
    (hc : ContinuousOn (fderiv ℝ (Jac p)) D) :
    vertexCut g b₀ p z = normalize (cutOf g b₀ p z,z.1) := by
  have hx : (0,z.2) ∈ D := by simpa [slide] using hs 0 (left_mem_Icc.mpr zero_le_one) hz
  apply normalize_small h0
  apply cut_rescale
  rw [radial_identity hs hj hc hz,jac_central (hd _ hx) hv,sub_zero]

end Vacuum.Flow.Optical
