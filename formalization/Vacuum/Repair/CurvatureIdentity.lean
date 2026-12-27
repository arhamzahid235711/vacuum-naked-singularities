module

public import Vacuum.Repair.TwiceBianchi

/-!
# Coordinate curvature with lower-index connection and scalar partials
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {M : Lorentz} {x : Vec}

lemma lc_eq (hx : x ∈ M.domain) (l i j : Four) :
    lc M l i j x =
      (P i (ge M l j) x + P j (ge M l i) x - P l (ge M i j) x)/2 := by
  unfold lc ge P
  rw [M.koszul hx,D_apply₂_const _ (M.g_diff hx),D_apply₂_const _ (M.g_diff hx),
    D_apply₂_const _ (M.g_diff hx),M.Dg_symm hx (unit4 i) (unit4 l),
    M.Dg_symm hx (unit4 j) (unit4 l)]
  ring

lemma lc_eq_deriv (hx : x ∈ M.domain) (k l i j : Four) :
    P k (lc M l i j) x =
      M.g x (D (unit4 k) M.Γ x (unit4 i) (unit4 j)) (unit4 l) +
      M.g x (M.Γ x (unit4 k) (M.Γ x (unit4 i) (unit4 j))) (unit4 l) +
      M.g x (M.Γ x (unit4 k) (unit4 l)) (M.Γ x (unit4 i) (unit4 j)) := by
  unfold P lc
  have hd (u : Vec) := differentiableAt_const (𝕜:=ℝ) (x:=x) u
  rw [D_apply₂ _ (M.g_diff hx) (((M.Γ_diff hx).clm_apply (hd _)).clm_apply (hd _))
    (hd _),M.compatibility hx,D_apply₂_const _ (M.Γ_diff hx),D_const,map_zero,
    M.g_symm hx (M.Γ x (unit4 i) (unit4 j))]
  ring

lemma curvature_formula (hx : x ∈ M.domain) (i j k l : Four) :
    M.rm x (unit4 k) (unit4 j) (unit4 l) (unit4 i) =
      P k (lc M l i j) x - P j (lc M l i k) x +
      ∑ a, ∑ b, invg M x a b *
        (lc M a j l x * lc M b i k x - lc M a k l x * lc M b i j x) := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [lc_eq_deriv hx,lc_eq_deriv hx,metric_expand hx (M.Γ x (unit4 k) (unit4 l)),
    metric_expand hx (M.Γ x (unit4 j) (unit4 l))]
  unfold Lorentz.rm Lorentz.R lc
  rw [M.DΓ_symm hx _ (unit4 j),M.DΓ_symm hx _ (unit4 k),M.Γ_symm hx (unit4 j) (unit4 i),
    M.Γ_symm hx (unit4 k) (unit4 i)]
  simp only [map_add,map_sub,add_apply,sub_apply]
  ring

lemma ge_regular (hg : ContDiffAt ℝ ∞ M.g x) (i j : Four) :
    ContDiffAt ℝ ∞ (ge M i j) x :=
  (hg.clm_apply contDiffAt_const).clm_apply contDiffAt_const

lemma P_sum {ι : Type*} [Fintype ι] {f : ι → Scalar4} (a : Four)
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
    P a (fun y => ∑ i, f i y) x = ∑ i, P a (f i) x :=
  D_sum _ fun i _ => (h i).differentiableAt (by simp)

lemma P_mul {f g : Scalar4} (a : Four) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    P a (fun y => f y * g y) x = P a f x * g x + f x * P a g x := by
  unfold P D
  rw [fderiv_fun_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  change f x * fderiv ℝ g x (unit4 a) + g x * fderiv ℝ f x (unit4 a) = _
  ring

lemma P_half {f : Scalar4} (a : Four) (hf : ContDiffAt ℝ ∞ f x) :
    P a (fun y => f y/2) x = P a f x/2 := by
  simp only [div_eq_mul_inv]
  rw [P_mul a hf contDiffAt_const]
  simp [P]

lemma lc_second (hx : x ∈ M.domain) (hg : ContDiffAt ℝ ∞ M.g x) (k l i j : Four) :
    P k (lc M l i j) x =
      (P k (P i (ge M l j)) x + P k (P j (ge M l i)) x - P k (P l (ge M i j)) x)/2 := by
  have he : lc M l i j =ᶠ[𝓝 x] fun y =>
      (P i (ge M l j) y + P j (ge M l i) y - P l (ge M i j) y)/2 :=
    (M.isOpen.eventually_mem hx).mono fun _ hy => lc_eq hy l i j
  have hp (a b c) := P_smooth a (ge_regular hg b c)
  have ht := (hp i l j).add (hp j l i)
  rw [show P k (lc M l i j) x = P k _ x from D_congr he (unit4 k),
    P_half k (ht.sub (hp l i j))]
  change D (unit4 k) (fun y => P i (ge M l j) y + P j (ge M l i) y -
    P l (ge M i j) y) x / 2 = _
  rw [D_sub _ (ht.differentiableAt (by simp)) ((hp l i j).differentiableAt (by simp)),
    D_add _ ((hp i l j).differentiableAt (by simp)) ((hp j l i).differentiableAt (by simp))]
  rfl

end Einstein
end Vacuum.Repair
