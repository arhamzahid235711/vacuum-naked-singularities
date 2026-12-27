module

public import Vacuum.Geometry.PrimitiveCommute
public import Vacuum.Geometry.MixedNorm
public import Vacuum.Geometry.OpticalFront
import Mathlib.Tactic.FinCases

/-!
Conormal commutations along a genuine line of fixed v and angle on
either side of the front. A zero trace in a germ of the null front
forces all of its conormal traces to vanish.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set Complex Primitive
open scoped Topology

theorem iter_zero_trace {x : Vec} {f : Scalar} {n : ℕ} {I : List Slot} (hx : x 0 = 0)
    (hf : ContDiffAt ℝ n f x) (hI : I.length ≤ n)
    (ht : ∀ᶠ y in 𝓝 x, y 0 = 0 → f y = 0) : iter I f x = 0 := by
  induction I generalizing x with
  | nil => exact ht.self_of_nhds hx
  | cons i I ih =>
    have he : ∀ᶠ y in 𝓝 x, y 0 = 0 → iter I f y = (fun _ => 0) y := by
      filter_upwards [hf.eventually (Inputs.finite _),eventually_eventually_nhds.mpr ht]
        with y hy hh
      exact fun hz => ih hz hy (by simp at hI; omega) hh
    have hd : conormal i x 0 = 0 := by
      by_cases hi : i=0
      · simp [conormal,hi,hx]
      · simp [conormal,hi,Ne.symm hi]
    rw [iter,du,D_front_congr hx hd (iter_diff I hf hI) (differentiableAt_const _) he,D_const]

structure SignedRay where
  side : ℝ
  v : ℝ
  θ : Angles
  unit : |side| = 1

namespace SignedRay

def point (r : SignedRay) (t : ℝ) : Vec := ![r.side*t,r.v,r.θ 0,r.θ 1]

def source (r : SignedRay) (f : Scalar) (t : ℝ) := r.side • normal f (r.point t)

def smooth (r : SignedRay) (n : ℕ) (R : ℝ) (f : Scalar) :=
  ∀ t ∈ Icc 0 R, ContDiffAt ℝ (↑(n+1:ℕ)) f (r.point t)

variable (r : SignedRay) {t R : ℝ} {n : ℕ} {I : List Slot} {f : Scalar}

@[simp] theorem point_zero : r.point 0 0 = 0 := by simp [point]

theorem point_size (ht : 0 ≤ t) : |r.point t 0| = t := by
  change |r.side*t| = t
  rw [abs_mul,r.unit,one_mul,abs_of_nonneg ht]

theorem source_norm (f : Scalar) (t : ℝ) :
    ‖r.source f t‖^2 = normSq (normal f (r.point t)) := by
  rw [source,norm_smul,Real.norm_eq_abs,r.unit,one_mul,normSq_eq_norm_sq]

theorem point_deriv (t : ℝ) : HasDerivAt r.point (r.side • axis 0) t := by
  have he : r.point = fun s => r.point 0 + s • (r.side • axis 0) := by
    funext s i
    fin_cases i <;> simp [point,mul_comm]
  rw [he]
  simpa using ((hasDerivAt_id' t).smul_const (r.side • axis 0)).const_add (r.point 0)

theorem point_continuous : Continuous r.point :=
  continuous_iff_continuousAt.mpr fun t => (r.point_deriv t).continuousAt

theorem derive (hf : DifferentiableAt ℝ f (r.point t)) :
    HasDerivAt (f ∘ r.point) (r.source f t) t := by
  have he := hf.hasFDerivAt.comp_hasDerivAt t (r.point_deriv t)
  rw [map_smul] at he
  exact he

variable {r}

theorem smooth.value (h : r.smooth n R f) (hi : I.length ≤ n) :
    ContinuousOn (iter I f ∘ r.point) (Icc 0 R) := fun t ht =>
  ((iter_diff I (h t ht) (by omega)).continuousAt.comp r.point_continuous.continuousAt).continuousWithinAt

theorem smooth.gradient (h : r.smooth n R f) (hi : I.length ≤ n) :
    ContinuousOn (r.source (iter I f)) (Icc 0 R) := by
  intro t ht
  have hu := iter_reg I (h t ht) (n:=1) (by omega)
  have hv : ContinuousAt (normal (iter I f)) (r.point t) :=
    (normal_reg hu (n:=0) (by simp)).continuousAt
  exact ((hv.comp r.point_continuous.continuousAt).const_smul r.side).continuousWithinAt

theorem smooth.curve (h : r.smooth n R f) (hi : I.length ≤ n) :
    Curve R (iter I f ∘ r.point) (r.source (iter I f)) :=
  ⟨(h.value hi).mono Ioc_subset_Icc_self,(h.gradient hi).mono Ioc_subset_Icc_self,
    fun t ht => r.derive (iter_diff I (h t (Ioo_subset_Icc_self ht)) (by omega))⟩

end SignedRay
end Vacuum.Geometry.Spin.Spherical.Calc
