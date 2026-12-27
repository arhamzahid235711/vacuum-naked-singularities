module

public import Vacuum.Fixed.Spectrum

/-!
# Hodge weights on the even coexact sector

Take eigenforms normalized in the round metric, with the sign chosen
so that curl has positive multiplier. Changing Sobolev order from
k + 3 on coexact vectors to k + 2 on curl costs one weight. The
first included harmonic has degree two. The resulting change of
radius is independent of k, including at the lower topology.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Fixed

def curlScale (i : ℕ) := Real.sqrt (eigen (i+1) / (1 + eigen (i+1)))
def floorScale := Real.sqrt (6/7:ℝ)

theorem floorScale_pos : 0 < floorScale := by unfold floorScale; positivity

theorem scale_le (i : ℕ) : |curlScale i| ≤ 1 := by
  unfold curlScale
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one]
  exact (div_le_one (by linarith [eigen_nonneg (i+1)])).mpr (by linarith)

theorem le_scale (i : ℕ) : floorScale ≤ curlScale i := by
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (by linarith [eigen_nonneg (i+1)])]
  linarith [six_le_eigen_succ i]

theorem sharp : curlScale 0 = floorScale := by
  unfold curlScale floorScale eigen
  norm_num

def toCurl : Coeff →L[ℝ] Coeff := diagonal curlScale 1 zero_le_one scale_le

def fromCurl : Coeff →L[ℝ] Coeff :=
  diagonal (fun i => (curlScale i)⁻¹) floorScale⁻¹ (inv_nonneg.mpr floorScale_pos.le)
    (fun i => by
      rw [abs_inv,abs_of_pos (floorScale_pos.trans_le (le_scale i))]
      simpa only [one_div] using one_div_le_one_div_of_le floorScale_pos (le_scale i))

theorem leftCurl (x : Coeff) : fromCurl (toCurl x) = x := by
  apply lp.ext
  funext i
  exact inv_mul_cancel_left₀ (floorScale_pos.trans_le (le_scale i)).ne' (x i)

theorem rightCurl (x : Coeff) : toCurl (fromCurl x) = x := by
  apply lp.ext
  funext i
  exact mul_inv_cancel_left₀ (floorScale_pos.trans_le (le_scale i)).ne' (x i)

def curlEquiv : Coeff ≃L[ℝ] Coeff :=
  ContinuousLinearEquiv.ofContinuousLinearMap toCurl fromCurl
    (by ext1; exact rightCurl _) (by ext1; exact leftCurl _)

theorem norm_curl (x : Coeff) :
    floorScale * ‖x‖ ≤ ‖toCurl x‖ ∧ ‖toCurl x‖ ≤ ‖x‖ := by
  constructor
  · rw [← Real.norm_of_nonneg floorScale_pos.le,← norm_smul]
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖floorScale * x i‖ ≤ ‖curlScale i * x i‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg floorScale_pos.le,
      Real.norm_of_nonneg (floorScale_pos.trans_le (le_scale i)).le]
    exact mul_le_mul_of_nonneg_right (le_scale i) (norm_nonneg _)
  · simpa only [toCurl,one_mul] using norm_diag_le curlScale 1 zero_le_one scale_le x

theorem radius {r r₀ ε : ℝ} (hr : r ≤ floorScale * r₀) (he : 0 ≤ ε)
    {z v : Coeff} (hv : ‖v - ε • toCurl z‖ ≤ r * ε) :
    ‖fromCurl v - ε • z‖ ≤ r₀ * ε := by
  have h := (norm_curl (fromCurl v - ε • z)).1
  rw [map_sub,map_smul,rightCurl] at h
  apply le_of_mul_le_mul_left _ floorScale_pos
  rw [← mul_assoc]
  exact h.trans (hv.trans (mul_le_mul_of_nonneg_right hr he))

end Vacuum.Fixed
