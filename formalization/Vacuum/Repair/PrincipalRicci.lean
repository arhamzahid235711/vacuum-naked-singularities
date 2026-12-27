module

public import Vacuum.Repair.CurvatureIdentity

/-!
# The principal harmonic Ricci identity at the level of coefficients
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

lemma P_congr {f g : Scalar4} (a : Four) (h : f =ᶠ[𝓝 x] g) : P a f x = P a g x :=
  D_congr h _

lemma P_agree {f g : Scalar4} (a : Four) (h : f =ᶠ[𝓝 x] g) : P a f =ᶠ[𝓝 x] P a g :=
  h.eventuallyEq_nhds.mono fun _ hy => P_congr _ hy

lemma ge_symm (hx : x ∈ M.domain) (i j : Four) : ge M i j =ᶠ[𝓝 x] ge M j i :=
  (M.isOpen.eventually_mem hx).mono fun _ hy => M.g_symm hy _ _

lemma PP_ge_symm (hx : x ∈ M.domain) (a b i j : Four) :
    P a (P b (ge M i j)) x = P a (P b (ge M j i)) x :=
  P_congr a (P_agree b (ge_symm hx i j))

def principal (M : Lorentz) (x : Vec) (i j k l : Four) :=
  2 * (P k (lc M l i j) x - P j (lc M l i k) x) -
    P i (lc M j k l) x - P j (lc M i k l) x + P k (P l (ge M i j)) x

lemma principal_skew (hx : x ∈ M.domain) (hg : ContDiffAt ℝ ∞ M.g x)
    (i j k l : Four) :
    principal M x i j k l = -principal M x i j l k := by
  simp only [principal,lc_second hx hg]
  simp only [fun a b => PP_ge_symm hx a b l j, fun a b => PP_ge_symm hx a b k j,
    fun a b => PP_ge_symm hx a b l i,fun a b => PP_ge_symm hx a b k i,
    fun a b => PP_ge_symm hx a b l k]
  simp only [fun a b => P_comm k i (ge_regular hg a b),
    fun a b => P_comm k j (ge_regular hg a b),
    fun a b => P_comm l i (ge_regular hg a b),
    fun a b => P_comm l j (ge_regular hg a b),
    fun a b => P_comm j i (ge_regular hg a b)]
  ring

lemma principal_trace (hx : x ∈ M.domain) (hg : ContDiffAt ℝ ∞ M.g x)
    (i j : Four) : ∑ k, ∑ l, invg M x k l * principal M x i j k l = 0 := by
  have he : ∑ k, ∑ l, invg M x k l * principal M x i j k l =
      -(∑ k, ∑ l, invg M x k l * principal M x i j k l) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [invg_symm hx l k,principal_skew hx hg _ _ l k,mul_neg]
  exact eq_zero_of_neg_eq he.symm

end Einstein
end Vacuum.Repair
