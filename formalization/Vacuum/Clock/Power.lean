module

public import Vacuum.Clock.Hessian

/-!
# No loss of the singular exponent under an affine change of variables

We use a common bound on each of the first two derivatives of the inverse
clock on the full band. Only the profile Hessian costs a singular power.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Vacuum.Clock
open Band

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set X} {m M A L σ R S T : ℝ} {h : ℝ × X → ℝ} {z : ℝ × X}
    {c : X → ℝ} {g : ℝ × X → E}

theorem Valid.grad_cont (H : Valid K m M h) :
    ContinuousOn (fderiv ℝ (undo h)) (cylinder K) := fun _ hz =>
  ((H.inverse_reg hz).continuousAt_fderiv (by simp)).continuousWithinAt

theorem Valid.hess_cont (H : Valid K m M h) :
    ContinuousOn (hessian (undo h)) (cylinder K) := fun _ hz =>
  (((H.inverse_reg hz).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
    (by simp)).continuousWithinAt

theorem Valid.transfer (H : Valid K m M h) (hc : InRange K c)
    (hc' : InRange K (imageCut h c)) (hp : PowerBound K A L σ c (fderiv ℝ g))
    (hr : 0 ≤ R) (ht : 0 ≤ T)
    (hg : ∀ z ∈ cylinder K, ‖fderiv ℝ g z‖ ≤ R)
    (hi : ∀ z ∈ cylinder K, ‖fderiv ℝ (undo h) z‖ ≤ S)
    (hj : ∀ z ∈ cylinder K, ‖hessian (undo h) z‖ ≤ T) :
    PowerBound K (R*T + A*M^(1-σ)*S^2) (M*max L 1) σ (imageCut h c)
      (fderiv ℝ (g ∘ undo h)) := by
  have hM := zero_lt_one.trans_le H.large
  have hA := hp.nonneg
  have hL := hp.lip
  refine ⟨H.convex,by positivity,by positivity,hp.pos,hp.subunit,H.graph hc hp.graph,?_,?_,?_⟩
  · have hi' : ContinuousOn (undo h) (cylinder K) :=
      fun _ hz => (H.inverse_reg hz).continuousAt.continuousWithinAt
    exact ((hp.cont.comp hi' H.maps).clm_comp H.grad_cont).congr fun _ hz =>
      (H.germ hz).eq_of_nhds
  · exact fun _ hz he =>
      (H.twice hz (hp.classical _ (H.maps hz) (H.separate hc hz he))).differentiableAt
  intro z hz he
  have hm := H.maps hz
  have hn := H.separate hc hz he
  have hd : dist z.1 (imageCut h c z.2) ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hz.1.1,hz.1.2,(hc' _ hz.2).1,(hc' _ hz.2).2]
  have hw := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (dist_pos.mpr he) hd (sub_nonpos.mpr hp.subunit)
  have ha := (hp.bound _ hm hn).trans (mul_le_mul_of_nonneg_left
    (H.weight hc hz he hp.subunit) hA)
  rw [(H.twice hz (hp.classical _ hm hn)).fderiv, add_mul]
  apply (chain_norm _).trans
  refine add_le_add ?_ ?_
  · exact (mul_le_mul (hg _ hm) (hj _ hz) (norm_nonneg (hessian (undo h) z)) hr).trans
      (le_mul_of_one_le_right (mul_nonneg hr ht) hw)
  · have hb := pow_le_pow_left₀ (norm_nonneg _) (hi _ hz) 2
    exact (mul_le_mul ha hb (sq_nonneg _) (by positivity)).trans_eq (by ring)

end Vacuum.Clock
