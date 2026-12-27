module

public import Vacuum.Exterior.FrozenRay
public import Vacuum.Instability.Sheets

/-!
# Reading the prescribed shear in an optical chart
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Sheet
open Vacuum.Exterior.ODE

open Vacuum.Instability
namespace Clock

variable {c : Clock} {A : Front} {H : ℝ → Angular.Two}
  {x : Label} {B : ℝ} {v : ℝ} (P : c.SmallProfile A H x B)
include P

/-- This is the (2 Ω²)⁻¹ normalization in the original v-coordinate.
At the terminal cut the comparison needs only a C¹ representative
agreeing with the constructed values on the closed side. -/
theorem optical_reading (hv : v ∈ Ioc 0 c.a)
    {f : ℝ → Screen} (hd : DifferentiableAt ℝ f v)
    (he : EqOn f (fun t => c.metric P.frozen t x) (Ioc 0 c.a)) :
    let G := f v
    let X := (2*v^(-2*c.κ))⁻¹ • _root_.deriv f v
    (G⁻¹ * X).trace = c.theta P.frozen v x ∧
        X - (c.theta P.frozen v x / 2) • G = sym (H v x * (A.g x)⁻¹ * G) := by
  have hs := (P.metric_equation hv).mono (show Ioc 0 c.a ⊆ Icc 0 c.a from Ioc_subset_Icc_self)
  have hp : UniqueDiffWithinAt ℝ (Ioc 0 c.a) v := uniqueDiffOn_Ioc _ _ _ hv
  have hdiff := (hd.hasDerivAt.hasDerivWithinAt.derivWithin hp).symm.trans
    ((hs.congr he (he hv)).derivWithin hp)
  have ht : (H v x * (A.g x)⁻¹).trace = 0 := by
    rw [Matrix.trace_mul_comm,contract_trace P.metric]
    exact ((P.frozen.2 x).2 v hv).2.1
  dsimp only
  rw [he hv]
  exact read_back (P.positive v).1 ht (Real.rpow_pos_of_pos hv.1 _)
    hdiff

theorem physical_reading (hv : v ∈ Ioc 0 c.a) {F : Fields} {o : Sky}
    (hd : DifferentiableAt ℝ (fun t => Instability.Sheet.metric F o (-1) t x) v)
    (he : EqOn (fun t => Instability.Sheet.metric F o (-1) t x)
      (fun t => c.metric P.frozen t x) (Ioc 0 c.a))
    (hw : lapseSq F (-1) v o x = v^(-2*c.κ)) :
    Instability.Sheet.expansion F o (-1) v x = c.theta P.frozen v x ∧
    Instability.Sheet.H F o (-1) v x =
      sym (H v x * (A.g x)⁻¹ * Instability.Sheet.metric F o (-1) v x) := by
  have hG : (Instability.Sheet.metric F o (-1) v x).PosDef := by
    have hg : Instability.Sheet.metric F o (-1) v x = c.metric P.frozen v x := he hv
    rw [hg]
    exact (P.positive v).1
  have hr := optical_reading P hv hd he
  have hc : Instability.Sheet.expansion F o (-1) v x = c.theta P.frozen v x := by
    unfold Instability.Sheet.expansion Angular.tr
    rw [← contract_trace hG (Instability.Sheet.X F o (-1) v x)]
    unfold Instability.Sheet.X
    rw [hw]
    exact hr.1
  refine ⟨hc,?_⟩
  rw [Instability.Sheet.H,hc,Instability.Sheet.X,hw]
  exact hr.2

end Clock
end Sheet
end Vacuum.Exterior
