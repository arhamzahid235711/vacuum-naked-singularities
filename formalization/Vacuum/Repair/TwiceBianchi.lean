module

public import Vacuum.Repair.TraceRicci

/-!
# Twice-contracted Bianchi without vacuum or gauge assumptions
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

lemma sum4_exchange {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ k, ∑ l, f a b k l = ∑ k, ∑ l, ∑ a, ∑ b, f a b k l := by
  simp_rw [show ∀ a, (∑ b, ∑ k, ∑ l, f a b k l) = ∑ k, ∑ b, ∑ l, f a b k l from
    fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [show ∀ a, (∑ b, ∑ l, f a b k l) = ∑ l, ∑ b, f a b k l from
    fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]

variable {M : Lorentz} {x : Vec}

lemma trace_divR (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) (c : Vec) :
    ∑ a, ∑ b, invg M x a b * M.divR x (unit4 a) c (unit4 b) =
      -(∑ k, ∑ l, invg M x k l * M.nablaRic x (unit4 k) (unit4 l) c) := by
  have hd (a b : Four) : M.divR x (unit4 a) c (unit4 b) =
      ∑ k, ∑ l, invg M x k l *
        M.g x (M.nablaR x (unit4 k) (unit4 a) c (unit4 b)) (unit4 l) :=
    Finset.sum_congr rfl fun _ _ => (raise_index hx _ _).symm
  have hn (k l : Four) : M.nablaRic x (unit4 k) (unit4 l) c =
      ∑ a, ∑ b, invg M x a b *
        M.g x (M.nablaR x (unit4 k) (unit4 a) (unit4 l) c) (unit4 b) := by
    rw [← M.trace_nablaR hx h₃]
    exact Finset.sum_congr rfl fun _ _ => (raise_index hx _ _).symm
  simp only [hd,hn,Finset.mul_sum,← Finset.sum_neg_distrib]
  rw [sum4_exchange]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [M.nablaR_exchange hx h₃,M.nablaR_skew x _ (unit4 l),map_neg,neg_apply,
    invg_symm hx b a]
  ring

theorem twice_bianchi (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) (c : Vec) :
    ∑ a, ∑ b, invg M x a b *
      (M.nablaRic x (unit4 a) (unit4 b) c + M.nablaRic x (unit4 b) (unit4 a) c -
        M.nablaRic x c (unit4 a) (unit4 b)) = 0 := by
  have he : ∑ a, ∑ b, invg M x a b * M.nablaRic x (unit4 b) (unit4 a) c =
      ∑ a, ∑ b, invg M x a b * M.nablaRic x (unit4 a) (unit4 b) c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [invg_symm hx]
  have ht := trace_divR hx h₃ c
  simp_rw [M.contracted_bianchi hx h₃,fun a b => cov_ricci_symm hx (unit4 a) c (unit4 b)] at ht
  simp only [mul_sub,Finset.sum_sub_distrib] at ht
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,he]
  linear_combination ht

lemma derivative_bianchi (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x) (c : Four) :
    ∑ a, ∑ b, invg M x a b *
      (P a (ricc M b c) x + P b (ricc M a c) x - P c (ricc M a b) x -
        2 * M.ric x (M.Γ x (unit4 a) (unit4 b)) (unit4 c)) = 0 := by
  refine Eq.trans ?_ (twice_bianchi hx h₃ (unit4 c))
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold Lorentz.nablaRic P ricc
  rw [M.Γ_symm hx (unit4 b) (unit4 a),M.Γ_symm hx (unit4 c) (unit4 a),
    M.Γ_symm hx (unit4 c) (unit4 b),ricci_symm hx (M.Γ x (unit4 a) (unit4 c))]
  ring

end Einstein
end Vacuum.Repair
