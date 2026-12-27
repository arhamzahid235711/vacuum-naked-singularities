module

public import Vacuum.Flow.Geometric

/-!
# Recovery of a Hessian from the pure transverse derivative

The other required datum is just one tangential derivative of the
gradient. The same inequality applies to the difference of Hessians.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}


open Band
variable {K : Set X} {S : Set Y} {T : Set (ℝ × X)} {σ r A : ℝ}
    {f : ℝ × X → E} {F : ι → ℝ × X → E}
    {u : ℝ × X → ℝ × Y} {U : ι → ℝ × X → ℝ × Y}
    {g : ℝ × Y → V} {G : ι → ℝ × Y → V}

abbrev Transverse (X E : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := X →L[ℝ] (ℝ × X) →L[ℝ] E

def normalPart (H : Band.Hess X E) := H (1,0) (1,0)

def across (H : Band.Hess X E) : Transverse X E := H.comp (ContinuousLinearMap.inr ℝ ℝ X)

theorem expand_second (H : Band.Hess X E) (hs : ∀ p q, H p q = H q p) (v w : ℝ × X) :
    H v w = v.1 • (w.1 • normalPart H + across H w.2 (1,0)) + across H v.2 w := by
  have h (v w : ℝ × X) : H v w = v.1 • H (1,0) w + across H v.2 w := by
    have he : v = v.1 • ((1:ℝ),(0:X)) + (0,v.2) := by simp
    conv_lhs => rw [he,map_add,map_smul]
    rfl
  rw [h v,hs (1,0) w,h w]
  rfl

theorem split_bound (H : Band.Hess X E) (hs : ∀ p q, H p q = H q p) :
    ‖H‖ ≤ ‖normalPart H‖ + 2 * ‖across H‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro v w
  have h₁ (p : ℝ × X) : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ (p : ℝ × X) : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hw : ‖((1:ℝ),(0:X))‖ = 1 := by simp [Prod.norm_def]
  have hd : ‖across H w.2 (1,0)‖ ≤ ‖across H‖ * ‖w‖ := by
    have h := (across H).le_opNorm₂ w.2 (1,0)
    rw [hw,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (h₂ w) (norm_nonneg (across H)))
  rw [expand_second H hs v w]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have he := ((norm_add_le _ _).trans (add_le_add
    ((norm_smul w.1 (normalPart H)).le.trans (mul_le_mul_of_nonneg_right
      (h₁ w) (norm_nonneg _))) hd))
  have hdv := ((across H).le_opNorm₂ v.2 w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₂ v) (norm_nonneg (across H)))
      (norm_nonneg w))
  refine (add_le_add (mul_le_mul (h₁ v) he (norm_nonneg _) (norm_nonneg v)) hdv).trans ?_
  exact le_of_eq (by ring)


def transverse (f : ℝ × X → E) (z : ℝ × X) := normalPart (hessian f z)

def mixed (f : ℝ × X → E) (z : ℝ × X) :=
  fderiv ℝ (fun x => fderiv ℝ f (z.1,x)) z.2

theorem mixed_eq {z : ℝ × X} (h : ContDiffAt ℝ 2 f z) :
    mixed f z = across (hessian f z) := by
  have ht : HasFDerivAt (fun x => (z.1,x)) (ContinuousLinearMap.inr ℝ ℝ X) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id ..)
  exact (((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp
    (g := fderiv ℝ f) (f := fun x => (z.1,x)) z.2 ht).fderiv

theorem split_derivative {z : ℝ × X} (h : ContDiffAt ℝ 2 f z) :
    ‖hessian f z‖ ≤ ‖transverse f z‖ + 2 * ‖mixed f z‖ := by
  rw [mixed_eq h]
  exact split_bound _ (h.isSymmSndFDerivAt (by simp)).eq

theorem split_dist {z : ℝ × X} {g : ℝ × X → E} (h : ContDiffAt ℝ 2 f z)
    (k : ContDiffAt ℝ 2 g z) :
    dist (hessian f z) (hessian g z) ≤
      dist (transverse f z) (transverse g z) + 2 * dist (mixed f z) (mixed g z) := by
  rw [mixed_eq h,mixed_eq k,dist_eq_norm (hessian f z),dist_eq_norm (transverse f z),
    dist_eq_norm (across (hessian f z))]
  refine split_bound (hessian f z - hessian g z) fun v w => ?_
  exact congrArg₂ (· - ·) ((h.isSymmSndFDerivAt (by simp)).eq v w)
    ((k.isSymmSndFDerivAt (by simp)).eq v w)

end Vacuum.Flow
