module

public import Vacuum.Exterior.PhysicalPoles

/-!
Recovering both Cartesian drifts from the recorded meridional and azimuthal components
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

open Real

def polarSquare (t : ℝ) := 4*(1-t)/(1+t)

theorem latitude_strict {y : Label} (hy : y ≠ 0) {s : ℝ} (hs : s^2 = 1) :
    |lat s y| < 1 := by
  have hn := radial_pos hy
  have hw : w y < 1 := (div_lt_one (by linarith : 0 < 4+r2 y)).mpr (by linarith)
  rw [lat,abs_mul,abs_sign hs,one_mul,abs_lt]
  constructor <;> linarith [w_pos y]

theorem polarSquare_lat (y : Label) : polarSquare (lat 1 y) = r2 y := by
  unfold polarSquare lat
  have h : 1+1*(2*w y-1) ≠ 0 := by linarith [w_pos y]
  rw [div_eq_iff h]
  linarith [w_id y]

theorem polar (y : Label) : ∃ φ, longitude (-lat 1 y) φ = y := by
  let z : ℂ := ⟨y 0,y 1⟩
  have he : 2*√((1 + -lat 1 y)/(1 - -lat 1 y)) = ‖z‖ := by
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    have h₀ : 0 ≤ (1 + -lat 1 y)/(1 - -lat 1 y) := by
      have h := lat_range (s := 1) (by norm_num) y
      exact div_nonneg (by linarith [h.2]) (by linarith [h.1])
    rw [mul_pow,Real.sq_sqrt h₀,Complex.sq_norm]
    change _ = y 0 * y 0 + y 1 * y 1
    rw [← sq,← sq,← r2,← polarSquare_lat,polarSquare]
    ring
  refine ⟨z.arg,?_⟩
  unfold longitude
  rw [he]
  ext i
  fin_cases i
  · exact Complex.norm_mul_cos_arg z
  · exact Complex.norm_mul_sin_arg z

def roughJet (X : Zonal.Axial) (x : ℝ) : Jet :=
  ⟨-(X.P (-x) / R x),X.b (-x),0,0⟩

variable {A : Instability.Cut} {q : Zonal.Sky} {X : Zonal.Axial}

theorem north_drift (h : A.represents q X) {y : Label} (hy : y ≠ 0) :
    A.b north y = drift 1 (roughJet X) y := by
  have hm : -lat 1 y ∈ Zonal.strip := by
    apply abs_lt.mp
    rw [abs_neg]
    exact latitude_strict hy (by norm_num)
  obtain ⟨φ,he⟩ := polar y
  have hh := (h _ hm φ).2.2.2
  rw [he] at hh
  rw [hh]
  ext i
  fin_cases i <;> simp [rotate,drift,roughJet,R] <;> ring

theorem south_drift (ha : pull A A id) (h : A.represents q X) {y : Label} (hy : y ≠ 0) :
    A.b south y = drift (-1) (roughJet X) y := by
  have hi := inversion_ne hy
  have hh := (cut_laws ha hi).2
  rw [north_drift h hi,inverted_drift (s := 1) (by norm_num) _ hi,twice hy] at hh
  exact hh.symm

end Latitude
end Vacuum.Exterior
