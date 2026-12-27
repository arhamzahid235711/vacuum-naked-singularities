module

public import Vacuum.Repair.SmoothLaw

/-!
# Uniqueness of nonlinear solutions from data on a ball, in both time directions
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {r T R c t : ℝ} {p : Space} {z : Event}
    {L : Law ι r} {U V : Column ι}

lemma act_sub (A : Coefficients ι) (hu : ∀ i, SmoothAt (U i) z)
    (hv : ∀ i, SmoothAt (V i) z) (i : ι) :
    act A (U-V) i z = act A U i z - act A V i z := by
  simp only [act,Pi.sub_apply,fun j => sd_sub (hu j) (hv j),mul_sub,Finset.sum_sub_distrib]

namespace Solves
variable (h : Solves L T p R U) (g : Solves L T p R V)
include h g

lemma remainder_identity (hz : z ∈ cyl T p R) (i : ι) :
    remainder (L.freeze U) (U-V) i z =
      (∑ j, ∑ k, (L.A k i j (evaluate U z) - L.A k i j (evaluate V z)) * sd k (V j) z)
        + (L.B i (evaluate U z) - L.B i (evaluate V z)) := by
  rw [remainder,Pi.sub_apply,td_sub (h.regular i z hz) (g.regular i z hz),
    h.law z hz i,g.law z hz i,act_sub _ (fun j => h.regular j z hz) (fun j => g.regular j z hz)]
  simp only [act,Law.freeze,sub_mul,Finset.sum_sub_distrib]
  ring

lemma residual {u b : ℝ} (hu : u < T) (hb : b < R) (i : ι) :
    Dominated (cyl u p b) (magnitude (U-V)) (remainder (L.freeze U) (U-V) i) := by
  have hd (f) (hf : Coeff r f) := (coeff_difference h.ball g.ball hf).restrict
    (cyl_subset hu.le hb.le)
  have he (j k) := (hd _ (L.regularA k i j)).mul (((g.regular j).space k).bounded hu hb)
  let D : ι → Index → Spacetime := fun j k z =>
    (L.A k i j (evaluate U z) - L.A k i j (evaluate V z)) * sd k (V j) z
  have hs := Dominated.sum (fun j z => ∑ k, D j k z)
    (fun j => Dominated.sum (D j) (he j))
  exact (hs.add (hd _ (L.regularB i))).congr (fun z hz =>
    (h.remainder_identity g (cyl_subset hu.le hb.le hz) i).symm)

theorem agreement (hc : 0 ≤ c) (hv : L.transmission c)
    (he : ∀ y, ‖y-p‖ < R → ∀ i, U i (0,y) = V i (0,y))
    (ht : |z.1| < T) (hx : ‖z.2-p‖ + c*|z.1| < R) :
    ∀ i, U i z = V i z := by
  have hh := local_unique (Y := U-V) (A := L.freeze U)
    (fun i z hz => (h.regular i z hz).sub (g.regular i z hz)) h.principal
    (fun z hz k i j => L.symmetric k i j _ (h.ball z hz)) hc
    (fun z hz => hv _ (h.ball z hz))
    (fun _ hu _ hb i => h.residual g hu hb i)
    (fun y hy i => sub_eq_zero.mpr (he y hy i)) ht hx
  exact fun i => sub_eq_zero.mp (hh i)

end Solves

theorem Law.domain_of_dependence (L : Law ι r) :
    ∃ c > (0:ℝ), ∀ T p R U V, Solves L T p R U → Solves L T p R V →
      (∀ y, ‖y-p‖ < R → ∀ i, U i (0,y) = V i (0,y)) →
        ∀ z : Event, |z.1| < T → ‖z.2-p‖ + c*|z.1| < R → ∀ i, U i z = V i z := by
  obtain ⟨c,hc,hv⟩ := L.finite_speed
  exact ⟨c,hc,fun _ _ _ _ _ h g he _ => h.agreement g hc.le hv he⟩


end Wave
end Vacuum.Repair
