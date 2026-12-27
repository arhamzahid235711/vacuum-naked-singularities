module

public import Vacuum.Global.AdapterCov
public import Vacuum.Geometry.Riemann

/-!
# Curvature in physical charts

For two C² local metrics a C² isometric chart map is C³ by the
connection transformation law. Consequently the covariant commutator,
including the Ricci contraction, agrees in both charts. The regularity
upgrade here uses C¹ symbols on *both* sides.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global
open Geometry

theorem chart_c3 {H H' : CoordinateData} {Φ : R4 → R4} {x : R4}
    (h : ∀ᶠ z in 𝓝 x, IsometryJet H H' Φ z)
    (hΓ : ContDiffAt ℝ 1 H.Γ x) (hΓ' : ContDiffAt ℝ 1 H'.Γ (Φ x)) :
    ContDiffAt ℝ 3 Φ x := by
  have h₂ := h.self_of_nhds.reg
  have h₁ : ContDiffAt ℝ 1 Φ x := h₂.of_le (by norm_num)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ Φ) x := h₂.fderiv_right (by norm_num)
  have hdd : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ Φ)) x := by
    refine Lorentz.regular_by_eval (W := Vec →L[ℝ] Vec) (A := fderiv ℝ (fderiv ℝ Φ)) ?_
    intro a
    refine Lorentz.regular_by_eval (W := Vec) (A := fun y => fderiv ℝ (fderiv ℝ Φ) y a) ?_
    intro b
    have ha : ContDiffAt ℝ 1 (fun y => fderiv ℝ Φ y a) x := hd.clm_apply contDiffAt_const
    have hb : ContDiffAt ℝ 1 (fun y => fderiv ℝ Φ y b) x := hd.clm_apply contDiffAt_const
    have hc : ContDiffAt ℝ 1 (fun y => H.Γ y a b) x :=
      (hΓ.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    apply ((hd.clm_apply hc).sub (((hΓ'.comp x h₁).clm_apply ha).clm_apply hb)).congr_of_eventuallyEq
    filter_upwards [h] with y hy
    exact eq_sub_of_add_eq (hy.connection a b)
  have h₃ := contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := Φ) (x := x) (n := 2)
  have h₄ := contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := fderiv ℝ Φ) (x := x) (n := 1)
  simp only [Nat.cast_one,Nat.cast_ofNat,one_add_one_eq_two] at h₃ h₄
  exact h₃.mpr ⟨fderiv ℝ Φ,⟨_,h,fun _ hy => hy.deriv⟩,
    h₄.mpr ⟨_,⟨_,h,fun _ hy => hy.J_deriv⟩,hdd⟩⟩

/-- Cyclicity of the coordinate contraction, on the common model space. -/
theorem diagonal_comm (A B : Vec →ₗ[ℝ] Vec) :
    (∑ i, A (B (axis i)) i) = ∑ i, B (A (axis i)) i := by
  have expand (F : Vec →ₗ[ℝ] Vec) (x : Vec) (i : Fin 4) :
      F x i = ∑ j, x j * F (axis j) i := by
    conv_lhs => rw [← vec_expand x]
    simp [map_sum,Finset.sum_apply]
  simp_rw [expand A (B _) _,expand B (A _) _]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem diagonal_equiv {A B : Vec →ₗ[ℝ] Vec} {J : Vec →L[ℝ] Vec}
    (hJ : J.IsInvertible) (h : ∀ v, B (J v) = J (A v)) :
    (∑ i, B (axis i) i) = ∑ i, A (axis i) i := by
  obtain ⟨E,hE⟩ := hJ
  subst J
  have h' (v : Vec) : B v = E (A (E.symm v)) := by
    simpa using h (E.symm v)
  simpa [h'] using diagonal_comm (E.toLinearEquiv.toLinearMap.comp A)
    E.symm.toLinearEquiv.toLinearMap

variable {M N : Lorentz} {T U : Vec → Vec} {Φ : Vec → Vec} {x : Vec}

/-- An oriented local isometric change of chart on a germ. -/
structure ChartIsometry (M N : Lorentz) (T U : Vec → Vec) (Φ : Vec → Vec) (x : Vec) : Prop where
  src : x ∈ M.domain
  tgt : Φ x ∈ N.domain
  jets : ∀ᶠ y in 𝓝 x, IsometryJet (orientedData M T) (orientedData N U) Φ y

namespace ChartIsometry
variable (h : ChartIsometry M N T U Φ x)
include h

theorem regular : ContDiffAt ℝ 3 Φ x :=
  chart_c3 h.jets (M.Γ_c1 h.src) (N.Γ_c1 h.tgt)

theorem cov {Y : Vec → Vec} (hY : DifferentiableAt ℝ Y x) (a : Vec) :
    N.cov Φ a (fun y => fderiv ℝ Φ y (Y y)) x =
      fderiv ℝ Φ x (M.cov id a Y x) :=
  h.jets.self_of_nhds.cov (σ := id) a differentiableAt_id hY

theorem cov_cov (a b c : Vec) :
    N.cov Φ a (N.cov Φ b (fun y => fderiv ℝ Φ y c)) x =
      fderiv ℝ Φ x (M.cov id a (M.cov id b (fun _ => c)) x) := by
  have hv : DifferentiableAt ℝ (M.cov id b (fun _ => c)) x :=
    M.cov_diff (σ := id) (p := x) h.src contDiffAt_id contDiffAt_const b
  rw [← h.cov hv]
  apply N.cov_congr
  filter_upwards [h.jets] with y hy
  exact hy.cov (σ := id) (p := y) (Y := fun _ => c) b differentiableAt_id
    (differentiableAt_const _)

theorem curvature (a b c : Vec) :
    N.R (Φ x) (fderiv ℝ Φ x a) (fderiv ℝ Φ x b) (fderiv ℝ Φ x c) =
      fderiv ℝ Φ x (M.R x a b c) := by
  have hJ : ContDiffAt ℝ 2 (fun y => fderiv ℝ Φ y c) x :=
    (h.regular.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hR := N.cov_comm (σ := Φ) h.tgt (h.regular.of_le (by norm_num)) hJ a b
  rw [h.cov_cov,h.cov_cov,← map_sub,
    M.cov_comm (σ := id) (p := x) h.src contDiffAt_id contDiffAt_const a b,D_id,D_id] at hR
  exact hR.symm

theorem ricci (b c : Vec) :
    N.ric (Φ x) (fderiv ℝ Φ x b) (fderiv ℝ Φ x c) = M.ric x b c :=
  diagonal_equiv (B := N.REnd (Φ x) (fderiv ℝ Φ x b) (fderiv ℝ Φ x c))
    (A := M.REnd x b c) h.jets.self_of_nhds.invertible (fun a => h.curvature a b c)

end ChartIsometry

/-- A metric pullback on a germ and the time sign at the base point suffice. -/
theorem chartIsometry_of_metric (hM : Oriented M T) (hN : Oriented N U)
    (hx : x ∈ M.domain) (hy : Φ x ∈ N.domain) (hΦ : ContDiffAt ℝ 2 Φ x)
    (he : ∀ᶠ y in 𝓝 x, ∀ u v, M.g y u v =
      N.g (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v))
    (ht : N.g (Φ x) (U (Φ x)) (fderiv ℝ Φ x (T x)) < 0) :
    ChartIsometry M N T U Φ x := by
  have h₁ := hΦ.continuousAt
  have h₂ := (N.regular _ hy).continuousAt.comp h₁
  have h₃ := (hN.cont.continuousAt (N.isOpen.mem_nhds hy)).comp h₁
  have h₄ := ((hΦ.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply
    (hM.cont.continuousAt (M.isOpen.mem_nhds hx))
  have ht' := ((h₂.clm_apply h₃).clm_apply h₄).eventually (eventually_lt_nhds ht)
  refine ⟨hx,hy,?_⟩
  filter_upwards [M.isOpen.mem_nhds hx,h₁.preimage_mem_nhds (N.isOpen.mem_nhds hy),
    hΦ.eventually (by norm_num),he.eventually_nhds,ht'] with y h₅ h₆ h₇ h₈ h₉
  exact ⟨(hM.regular h₅).1,(hN.regular h₆).1,h₇,h₈,h₉⟩

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I) {i j : I} {p : X}

theorem chart_iso (hi : p ∈ (A.base i).source) (hj : p ∈ (A.base j).source) :
    ChartIsometry (A.lorentz i) (A.lorentz j) (A.data i).T (A.data j).T
      (A.base j ∘ (A.base i).symm) (A.base i p) := by
  have h := A.change i j _ hi hj
  have h₁ : A.base i p ∈ (A.lorentz i).domain := (A.base i).map_source hi
  have h₂ : (A.base j ∘ (A.base i).symm) (A.base i p) ∈ (A.lorentz j).domain := by
    rw [Function.comp_apply,(A.base i).left_inv hi]
    exact (A.base j).map_source hj
  exact chartIsometry_of_metric (A.lorentz_oriented i) (A.lorentz_oriented j)
    h₁ h₂ h.reg h.metric h.future

/-- The vacuum equation uses the curvature of the metric, in every
physical chart. -/
def IsVacuum : Prop := ∀ i, (A.lorentz i).IsVacuum

theorem vacuum_of_cover (h : ∀ p, ∃ j, p ∈ (A.base j).source ∧
    ∀ b c, (A.lorentz j).ric (A.base j p) b c = 0) : A.IsVacuum := by
  intro i y hy b c
  have hy' : y ∈ (A.base i).target := hy
  obtain ⟨j,hj,h₀⟩ := h ((A.base i).symm y)
  have hu := (A.chart_iso ((A.base i).map_target hy') hj).ricci b c
  rw [(A.base i).right_inv hy'] at hu
  rw [← hu]
  exact h₀ _ _

end PhysicalAtlas
end Vacuum.Global
