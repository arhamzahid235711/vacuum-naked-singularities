module

public import Vacuum.Repair.Embedding

/-!
# Translation, central differences and their skew-adjoint identity
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

def move (u : Space) (f : Scalar) : Scalar := fun x => f (x+u)

def central (τ : ℝ) (i : Index) (f : Scalar) : Scalar :=
  (τ+τ)⁻¹ • (move (τ • axis i) f - move (-(τ • axis i)) f)

variable {A B τ : ℝ} {f g : Scalar}

lemma move_smooth (hf : ContDiff ℝ ∞ f) (u : Space) : ContDiff ℝ ∞ (move u f) :=
  hf.comp (contDiff_id.add contDiff_const)

lemma Test.move (hf : Test f) (u : Space) : Test (move u f) :=
  ⟨move_smooth hf.smooth u,hf.compact.comp_homeomorph (Homeomorph.addRight u)⟩

lemma square_move (u : Space) (f : Scalar) : square (move u f) = square f :=
  integral_add_right_eq_self (fun x => f x^2) u

lemma L2Bound.move (hf : L2Bound A f) (u : Space) : L2Bound A (move u f) :=
  ⟨hf.toTest.move u,hf.nonneg, by rw [square_move]; exact hf.bound⟩

lemma move_diff (hf : Differentiable ℝ f) (u : Space) (i : Index) :
    diff i (move u f) = move u (diff i f) := by
  funext x
  have hd := (hf (x+u)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const u)
  unfold diff move
  erw [hd.fderiv]
  rfl

lemma move_jet (hf : ContDiff ℝ ∞ f) (u : Space) (w : Word) :
    jet w (move u f) = move u (jet w f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons,ih,move_diff ((jet_smooth hf w).differentiable (by simp))]
    rfl

lemma Test.central (hf : Test f) (τ : ℝ) (i : Index) : Test (central τ i f) :=
  ((hf.move _).sub (hf.move _)).smul _

lemma central_jet (hf : ContDiff ℝ ∞ f) (τ : ℝ) (i : Index) (w : Word) :
    jet w (central τ i f) = central τ i (jet w f) := by
  rw [central, jet_smul_smooth (f := move _ f - move _ f)
      ((move_smooth hf _).sub (move_smooth hf _)),
    jet_sub_smooth (move_smooth hf _) (move_smooth hf _), move_jet hf, move_jet hf]
  rfl

lemma pair_move_right (f g : Scalar) (u : Space) :
    pair f (move u g) = pair (move (-u) f) g := by
  have hh := integral_add_right_eq_self (fun x => move (-u) f x * g x) (μ := volume) u
  simpa only [pair,move,add_neg_cancel_right] using hh

lemma central_skew (hf : Test f) (hg : Test g) (τ : ℝ) (i : Index) :
    pair f (central τ i g) = - pair g (central τ i f) := by
  rw [central,central,pair_smul_right,pair_smul_right,
    hf.pair_sub_right (hg.move _) (hg.move _),
    hg.pair_sub_right (hf.move _) (hf.move _),pair_move_right,pair_move_right,neg_neg,
    pair_comm _ g,pair_comm _ g]
  ring

lemma L2Bound.central_crude (hf : L2Bound A f) (hτ : 0 < τ) (i : Index) :
    L2Bound (A/τ) (central τ i f) := by
  have hh := ((hf.move (τ • axis i)).sub (hf.move (-(τ • axis i)))).smul (τ+τ)⁻¹
  rw [abs_of_pos (by positivity : 0 < (τ+τ)⁻¹),show (τ+τ)⁻¹*(A+A) = A/τ by field_simp] at hh
  exact hh

lemma central_apply (τ : ℝ) (i : Index) (f : Scalar) (x : Space) :
    central τ i f x = (f (x+τ • axis i)-f (x-τ • axis i))/(τ+τ) := by
  simp [central,move,div_eq_inv_mul,sub_eq_add_neg]

theorem central_slope (hf : Differentiable ℝ f) (hτ : 0 < τ) (i : Index) (x : Space) :
    ∃ c ∈ Ioo (-τ) τ, central τ i f x = diff i f (x+c • axis i) := by
  obtain ⟨c,hc,he⟩ := slope_axis hf (by positivity : 0 < τ+τ) i (x-τ • axis i)
  have hh : x-τ • axis i + (τ+τ) • axis i = x + τ • axis i := by rw [add_smul]; abel
  have hh' : x-τ • axis i + c • axis i = x + (c-τ) • axis i := by rw [sub_smul]; abel
  rw [hh,hh'] at he
  exact ⟨c-τ,⟨by linarith [hc.1],by linarith [hc.2]⟩,by rw [central_apply,he]⟩

end Wave
end Vacuum.Repair
