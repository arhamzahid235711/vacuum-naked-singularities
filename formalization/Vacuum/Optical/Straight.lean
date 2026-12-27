module

public import Vacuum.Optical.Scalar
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact reconstruction on a shear-free end

Use two ordinary cuts, strictly beyond the last pulse. The area slope is
their first difference and the shape is transported unchanged. Thus one
does not have to differentiate the converging family in the radial
direction to recover the angular derivatives of the limiting slope.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Optical.Ray
open Geometry

variable {q : Ray} {r s R t : ℝ}

structure Straight (q : Ray) (r : ℝ) : Prop where
  start : 0 ≤ r
  factor : ∀ s, r < s → area (q.G s) = s * q.F (compact s)
  shape : ∀ s, r < s → conformal (q.G s) = q.C (compact s)
  unimodular : ∀ s, r < s → (q.C (compact s)).det = 1
  areaDiff : ∀ s, r < s → DifferentiableAt ℝ (area ∘ q.G) s
  formDiff : ∀ s, r < s → ∀ i j, DifferentiableAt ℝ
    (fun t => q.C (compact t) i j) s
  constraint : ∀ s, r < s → q.ConstraintAt s
  free : ∀ s, r < s → cutShear q.G s = 0


theorem Regular.straight (h : q.Regular) (hr : 0 ≤ r)
    (hc : ∀ s, r < s → q.ConstraintAt s) (hs : ∀ s, r < s → cutShear q.G s = 0) :
    q.Straight r :=
  ⟨hr,fun s ht => h.factor s (hr.trans_lt ht),fun s ht => h.shape s (hr.trans_lt ht),
    fun _ ht => h.unimodular _ (compact_mem (hr.trans_lt ht)),
    fun _ ht => (h.area_deriv (hr.trans_lt ht)).differentiableAt,
    fun _ ht i j => (parameter_change (h.first _ (compact_mem (hr.trans_lt ht)))
      (hr.trans_lt ht) i j).differentiableAt,hc,hs⟩

theorem on_tail {u : ℝ → ℝ} (h : ∀ t, r < t → HasDerivAt u 0 t)
    (hs : r < s) (ht : r < t) : u s = u t :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hs ht

theorem Straight.area_slope (h : q.Straight r) (hs : r < s) (ht : r < t) :
    deriv (area ∘ q.G) s = deriv (area ∘ q.G) t := by
  apply on_tail _ hs ht
  intro x hx
  have hu := h.constraint x hx
  simp only [ConstraintAt,h.free x hx,mul_zero,Matrix.trace_zero,zero_mul] at hu
  exact hu

theorem Straight.difference (h : q.Straight r) (hs : r < s) (ht : r < t) :
    area (q.G s) - area (q.G t) = (s-t) * deriv (area ∘ q.G) t := by
  let k := deriv (area ∘ q.G) t
  have hd (x : ℝ) (hx : r < x) : HasDerivAt (fun y => area (q.G y) - y*k) 0 x := by
    have hu := (h.areaDiff x hx).hasDerivAt.sub ((hasDerivAt_id' x).mul_const k)
    rw [h.area_slope hx ht,one_mul,show deriv (area ∘ q.G) t = k from rfl,sub_self] at hu
    exact hu
  have he := on_tail hd hs ht
  change area (q.G s) - s*k = area (q.G t) - t*k at he
  change _ = (s-t)*k
  linear_combination he


theorem Straight.shape_zero (h : q.Straight r) (hs : r < s) :
    sdiff (q.C ∘ compact) s = 0 := by
  have hf := h.free s hs
  have hh : conformal ∘ q.G =ᶠ[𝓝 s] q.C ∘ compact :=
    (lt_mem_nhds hs).mono fun t ht => h.shape t ht
  have hd : sdiff (conformal ∘ q.G) s = sdiff (q.C ∘ compact) s := by
    ext i j
    exact (hh.fun_comp fun m => m i j).deriv_eq
  rw [cutShear,hd,h.shape s hs,shear] at hf
  have he := (smul_eq_zero.mp hf).resolve_left (by norm_num)
  have hn : IsUnit (q.C (compact s)).det := h.unimodular s hs ▸ isUnit_one
  rw [← Matrix.mul_nonsing_inv_cancel_left (q.C (compact s)) (sdiff (q.C ∘ compact) s) hn,
    he,mul_zero]

theorem Straight.same_shape (h : q.Straight r) (hs : r < s) (ht : r < t) :
    q.C (compact s) = q.C (compact t) := by
  ext i j
  apply on_tail (u := fun v => q.C (compact v) i j) _ hs ht
  intro v hv
  have he : deriv (fun y => q.C (compact y) i j) v = 0 :=
    congrArg (fun m => m i j) (h.shape_zero hv)
  exact he ▸ (h.formDiff v hv i j).hasDerivAt

theorem Straight.slope_two (h : q.Straight r) (hr : r < R) :
    deriv (area ∘ q.G) R = 2 * q.F (compact (2*R)) - q.F (compact R) := by
  have hp := h.start.trans_lt hr
  have hx : r < 2*R := by linarith
  have hd := h.difference hx hr
  rw [h.factor _ hx,h.factor _ hr] at hd
  apply mul_left_cancel₀ hp.ne'
  linear_combination -hd

end Vacuum.Optical.Ray
