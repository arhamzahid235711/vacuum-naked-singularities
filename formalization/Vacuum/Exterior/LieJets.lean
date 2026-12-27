module

public import Vacuum.Exterior.SectionJets

/-!
Joint angular control of the deformation and raised trace
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

variable {ι : Type} {l : Filter ι} {a : ι → Label} {y : Label}
  {g G : Angular.Two} {f : ι → Angular.Two}
  {b : Angular.One} {u : ι → Angular.One}

theorem inverse_smooth {W : Screen} (hw : W.det ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun T : Screen => T⁻¹) W := by
  have hc (i j : Fin 2) : ContDiff ℝ n (fun T : Screen => T i j) := (Sheet.entry i j).contDiff
  have hd : ContDiff ℝ n (fun T : Screen => T.det) := by
    simp only [Matrix.det_fin_two]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have he : (fun T : Screen => T⁻¹) = fun T => T.det⁻¹ • Sheet.adj T := by
    funext T
    rw [Matrix.inv_def,Ring.inverse_eq_inv',Sheet.adj_apply]
  rw [he]
  exact (hd.contDiffAt.inv hw).smul Sheet.adj.contDiff.contDiffAt

theorem trace_smooth (n : WithTop ℕ∞) : ContDiff ℝ n (fun T : Screen => T.trace) := by
  rw [← funext Sheet.tr_apply]
  exact Sheet.tr.contDiff

namespace First

theorem inv (h : First l a y f g) (hg : (g y).det ≠ 0) :
    First l a y (fun i z => (f i z)⁻¹) (fun z => (g z)⁻¹) :=
  h.comp (inverse_smooth hg 1)

theorem mul {p : ι → Angular.Two} (h : First l a y f g) (hp : First l a y p G) :
    First l a y (fun i z => f i z * p i z) (fun z => g z * G z) :=
  (h.prod hp).comp (H := fun w => w.1 * w.2) (by fun_prop)

theorem tr (h : First l a y f g) :
    First l a y (fun i z => (f i z).trace) (fun z => (g z).trace) :=
  h.comp (trace_smooth 1).contDiffAt

theorem lie (h : First l a y f g) (hb : First l a y u b)
    (h₁ : First l a y (fun i => fderiv ℝ (f i)) (fderiv ℝ g))
    (h₂ : First l a y (fun i => fderiv ℝ (u i)) (fderiv ℝ b))
    (hg : ContDiffAt ℝ 1 g y) (hg' : ∀ᶠ i in l, ContDiffAt ℝ 1 (f i) (a i))
    (hu : ContDiffAt ℝ 1 b y) (hu' : ∀ᶠ i in l, ContDiffAt ℝ 1 (u i) (a i)) :
    First l a y (fun i => Angular.lie (u i) (f i)) (Angular.lie b g) := by
  have hm := h₂.comp Change.mat.contDiff.contDiffAt
  have ht := hm.comp Sheet.transpose.contDiff.contDiffAt
  have hv := (h₁.prod hb).comp (H := fun p => p.1 p.2) (contDiffAt_fst.clm_apply contDiffAt_snd)
  have he {v : Angular.One} {q : Angular.Two} {x : Label}
      (hq : ContDiffAt ℝ 1 q x) (hv : ContDiffAt ℝ 1 v x) :
      Angular.lie v q =ᶠ[𝓝 x] fun z =>
        D (v z) q z + Change.mat (fderiv ℝ v z) * q z +
          q z * Sheet.transpose (Change.mat (fderiv ℝ v z)) := by
    filter_upwards [hq.eventually (by simp),hv.eventually (by simp)] with z hq' hv'
    rw [Front.lie_formula v (hq'.differentiableAt one_ne_zero),
      Change.jac_eq (hv'.differentiableAt one_ne_zero)]
    rfl
  exact ((hv.add (hm.mul h)).add (h.mul ht)).congr
    ((hg'.and hu').mono fun _ hi => he hi.1 hi.2) (he hg hu)

end First
end Incoming
end Vacuum.Exterior
