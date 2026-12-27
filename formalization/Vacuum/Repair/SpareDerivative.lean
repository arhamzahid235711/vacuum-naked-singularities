module

public import Vacuum.Repair.ChangeScale

/-!
# One spare pointwise derivative supplies the local weighted Hölder estimates
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

def spareCost (m : ℕ) (b : ℝ) : ℝ := 3 * 2 ^ (b+(m:ℝ)+1)

lemma spareCost_one (m : ℕ) {b : ℝ} (hb : 0 ≤ b) : 1 ≤ spareCost m b := by
  have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by positivity : 0 ≤ b+(m:ℝ)+1)
  unfold spareCost
  linarith

variable {m : ℕ} {f : Scalar} {a K b α : ℝ}

theorem pointwise_lipschitz (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ x, Pointwise (m+1) b (radius a x) K x f)
    (w : Word) (hw : w.length ≤ m) (x y : Space) (hxy : ‖x-y‖ ≤ radius a x / 2) :
    |jet w f x - jet w f y| ≤
      spareCost m b * K * ‖x-y‖ * radius a x ^ (-(b+w.length+1)) := by
  let A := K * 2^(b+(m:ℝ)+1) * radius a x ^ (-(b+w.length+1))
  have H (i : Index) (z : Space) (hz : ‖x-z‖ ≤ radius a x/2) :
      |diff i (jet w f) z| ≤ A := by
    have hr := radius_pos ha x
    have hh := ((h z).changeScale (radius_pos ha z) hr (by norm_num : (1:ℝ) ≤ 2)
      (by linarith [radius_triangle a x z]) hb).bound (i::w) (by simpa)
    simpa [A,add_assoc] using hh
  have hh := finite_difference (half_pos (radius_pos ha x)).le hxy
    (fun z => jet_differentiable_at (h z).regular w (by omega))
    (fun _ => A) H
  apply hh.trans
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Index, Fintype.card_fin,
    Nat.cast_ofNat, A, spareCost]
  exact le_of_eq (by ring)

lemma spare_holder {R t j : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (he : t ≤ R)
    (hα : 0 < α) (hα' : α < 1) :
    t * R ^ (-(j+1)) ≤ t^α * R ^ (-(j+α)) := by
  have h₁ : t = t^α * t^(1-α) := by
    rw [← Real.rpow_add_of_nonneg ht hα.le (by linarith),add_sub_cancel,
      Real.rpow_one]
  calc
    _ = t^α * t^(1-α) * R ^ (-(j+1)) := congrArg (· * R ^ (-(j+1))) h₁
    _ ≤ t^α * R^(1-α) * R ^ (-(j+1)) := by
      gcongr
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hR]; ring_nf

theorem pointwise_weighted (ha : 0 < a) (hb : 0 ≤ b) (hα : 0 < α) (hα' : α < 1)
    (h : ∀ x, Pointwise (m+1) b (radius a x) K x f) :
    Weighted m α b a (spareCost m b*K) f := by
  have hk := (h 0).nonneg
  have hs := spareCost_one m hb
  have hs' : 0 ≤ spareCost m b := by linarith
  refine ⟨by positivity,contDiff_iff_contDiffAt.mpr (fun x =>
    ((h x).lower (Nat.le_succ m)).regular),?_,?_⟩
  · intro w hw x
    exact ((h x).mono (radius_pos ha x) (le_mul_of_one_le_left hk hs)).bound w (by omega)
  intro w hw x y hxy
  have hr := radius_pos ha x
  apply (pointwise_lipschitz ha hb h w hw x y (by linarith)).trans
  rw [mul_assoc (spareCost m b * K),mul_assoc (spareCost m b * K)]
  exact mul_le_mul_of_nonneg_left (spare_holder hr (norm_nonneg _) (by linarith) hα hα')
    (by positivity)

end Vacuum.Repair
