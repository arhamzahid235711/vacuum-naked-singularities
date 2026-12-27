module

public import Vacuum.Global.DiskTrace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Spacelike levels and their future normals

Metric duality is solved directly on the four-dimensional coordinate
space. The inverse metric is continuous at each nondegenerate point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

theorem Lorentzian.invertible {g : Bilinear4} (h : Lorentzian g) : g.IsInvertible := by
  have hi : Function.Injective g := by
    intro x y e
    apply sub_eq_zero.mp
    apply h.nondegenerate
    intro v
    rw [map_sub,e,sub_self]
    rfl
  let l : (R4 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (R4 →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  have hd : Module.finrank ℝ R4 = Module.finrank ℝ (R4 →L[ℝ] ℝ) := by
    rw [← l.finrank_eq,Module.finrank_linearMap ℝ ℝ R4 ℝ,Module.finrank_self,mul_one]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := g.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective g.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

namespace CoordinateData
variable (D : CoordinateData)
def dualLevel (L : R4 → ℝ) (x : R4) := (D.g x).inverse (fderiv ℝ L x)

variable {D} {L : R4 → ℝ} {x u : R4}

theorem RegularAt.dual (h : D.RegularAt x) (L : R4 → ℝ) (v : R4) :
    fderiv ℝ L x v = D.g x (D.dualLevel L x) v :=
  DFunLike.congr_fun (h.signature.invertible.inverse_apply_eq.mp
    (show (D.g x).inverse (fderiv ℝ L x) = D.dualLevel L x from rfl)) v

theorem RegularAt.dual_continuous (h : D.RegularAt x) (hL : ContDiffAt ℝ 3 L x) :
    ContinuousAt (D.dualLevel L) x :=
  ((h.signature.invertible.contDiffAt_map_inverse (n := 1)).continuousAt.comp h.metric).clm_apply
    (hL.continuousAt_fderiv (by norm_num))

theorem RegularAt.timelike_near (h : D.RegularAt x) (hL : ContDiffAt ℝ 3 L x)
    (hu : D.timelike x u) (he : ∀ v, fderiv ℝ L x v = D.g x u v) :
    ∀ᶠ y in 𝓝 x, D.timelike y (D.dualLevel L y) := by
  have hu' : D.dualLevel L x = u :=
    h.signature.invertible.inverse_apply_eq.mpr (ContinuousLinearMap.ext he)
  have hg := h.dual_continuous hL
  have h₁ := (h.metric.clm_apply hg).clm_apply hg
  have h₂ := (h.metric.clm_apply h.time).clm_apply hg
  have hz : D.timelike x (D.dualLevel L x) := by rw [hu']; exact hu
  exact (h₁.tendsto.eventually (eventually_lt_nhds hz.1)).and
    (h₂.tendsto.eventually (eventually_lt_nhds hz.2))

def normalized (D : CoordinateData) (x u : R4) : R4 :=
  (Real.sqrt (-D.g x u u))⁻¹ • u

theorem unit_normal (hu : D.timelike x u) :
    D.timelike x (D.normalized x u) ∧ D.g x (D.normalized x u) (D.normalized x u) = -1 := by
  have hp : 0 < -(D.g x u u) := neg_pos.mpr hu.1
  have hs := Real.sqrt_pos.mpr hp
  have he : D.g x (D.normalized x u) (D.normalized x u) = -1 := by
    have hsq := Real.sq_sqrt hp.le
    have scale (a : ℝ) (b : R4 →L[ℝ] ℝ) (u : R4) : (a • b) u = a * b u := rfl
    simp only [normalized,map_smul,scale,smul_eq_mul]
    field_simp
    linarith only [hsq]
  refine ⟨⟨by rw [he]; norm_num,?_⟩,he⟩
  rw [normalized,map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hs) hu.2

theorem unit_orthogonal (h : D.RegularAt x) (L : R4 → ℝ) (v : R4) (hv : fderiv ℝ L x v = 0) :
    D.g x (D.normalized x (D.dualLevel L x)) v = 0 := by
  rw [normalized,map_smul]
  change (Real.sqrt _)⁻¹ * D.g x (D.dualLevel L x) v = 0
  rw [← h.dual L v,hv,mul_zero]

end CoordinateData
end Vacuum.Global
