module

public import Vacuum.Repair.LowerOrder

/-!
# Two-sided uniqueness for linear wave systems with smooth variable principal coefficients
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {T R c : ℝ} {p : Space} {z : Event}
    {B : DriftField} {C : SpatialField} {U : Column ι}

omit [Fintype ι] in
lemma zero_spatial (he : ∀ x, ‖x-p‖ < R → ∀ i, U i (0,x) = 0)
    {x : Space} (hx : ‖x-p‖ < R) (i : ι) (k : Index) :
    sd k (U i) (0,x) = 0 := by
  have hh : atTime (U i) 0 =ᶠ[𝓝 x] 0 := by
    filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds hx)] with y hy
    exact he y hy i
  change fderiv ℝ (atTime (U i) 0) x (axis k) = _
  rw [hh.fderiv_eq]
  simp

omit [Fintype ι] in
lemma lifted_zero (C : SpatialField)
    (he : ∀ x, ‖x-p‖ < R → ∀ i, U i (0,x) = 0)
    (hd : ∀ x, ‖x-p‖ < R → ∀ i, td (U i) (0,x) = 0) :
    ∀ x, ‖x-p‖ < R → ∀ a, liftedState C U a (0,x) = 0 := by
  rintro x hx ⟨i,_|(_|d)⟩
  · exact he x hx i
  · exact hd x hx i
  change speedField C d (0,x) * along d (U i) (0,x) = 0
  simp [along,zero_spatial he hx]

theorem Causal.unique (h : Causal T p R c B C)
    (hu : ∀ i, Regular T p R (U i))
    (hl : ∀ i, Lower T p R C U (fun z => wave (B z) (C z) (U i) z))
    (he : ∀ x, ‖x-p‖ < R → ∀ i, U i (0,x) = 0)
    (hd : ∀ x, ‖x-p‖ < R → ∀ i, td (U i) (0,x) = 0)
    (ht : |z.1| < T) (hx : ‖z.2-p‖ + c*|z.1| < R) :
    ∀ i, U i z = 0 := by
  have hh := local_unique (h.lift_regular hu) (h.principal ι)
    (fun _ _ k i j => blocks_symm _ _ k i j) h.speed
    (fun y hy => blocks_signal (h.signal y hy))
    (fun u hu' b hb i => h.lower_residual hu hl i u hu' b hb)
    (lifted_zero C he hd) ht hx
  exact fun i => hh (i,fieldSlot)

theorem Causal.homogeneous (h : Causal T p R c B C)
    (hu : ∀ i, Regular T p R (U i))
    (P : ι → ι → Axis → Spacetime) (Q : ι → ι → Spacetime)
    (hp : ∀ i j a, Regular T p R (P i j a)) (hq : ∀ i j, Regular T p R (Q i j))
    (hl : ∀ z ∈ cyl T p R, ∀ i, wave (B z) (C z) (U i) z =
      ∑ j, (Q i j z * U j z + ∑ a, P i j a z * gradient U z a j))
    (he : ∀ x, ‖x-p‖ < R → ∀ i, U i (0,x) = 0)
    (hd : ∀ x, ‖x-p‖ < R → ∀ i, td (U i) (0,x) = 0)
    (ht : |z.1| < T) (hx : ‖z.2-p‖ + c*|z.1| < R) :
    ∀ i, U i z = 0 := by
  apply h.unique hu _ he hd ht hx
  intro i
  have hf (j : ι) := Lower.sum (fun a z => P i j a z * gradient U z a j)
    fun a => (h.lower_gradient U j a).mul_left (hp i j a)
  exact (Lower.sum (fun j z => Q i j z * U j z + ∑ a, P i j a z * gradient U z a j)
    fun j => ((Lower.field T p R C U j).mul_left (hq i j)).add (hf j)).congr
      (fun y hy => (hl y hy i).symm)

end Hyper
end Vacuum.Repair
