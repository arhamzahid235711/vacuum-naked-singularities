module

public import Vacuum.Geometry.VacuumBulk
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The conformal weights of MS-2b. Expand the model bulk on arbitrary
slots, with the diagonal change D in pair zero and the correction P
in pair one both retained.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Complex

/-- The change D is the increment over the conformal weight u². -/
def conformal (u v d : ℝ) : Weights := ![u^2+d,2*u^2+v^2,u^2+2*v^2,v^2]

def conformalJet (u v d dL dN : ℝ) : Slot → WeightJet :=
  ![⟨u^2+d,dL,2*u+dN,0,0⟩,⟨2*u^2+v^2,2*v,4*u,0,0⟩,
    ⟨u^2+2*v^2,4*v,2*u,0,0⟩,⟨v^2,2*v,0,0,0⟩]

def correctionCost (u v ρ : ℝ) (Y : Pack) (P : ℂ) : ℝ :=
  (4*u+4*ρ*(2*u^2+v^2)) * (normSq (Y 2-P)-normSq (Y 2))

/-- The identity includes exactly one correction discrepancy. -/
theorem conformal_bulk (u v d dL dN : ℝ) (U : Polar) (hr : (v-u)*U.ρ = 1)
    (Y : Pack) (P : ℂ) :
    modelBulk (conformalJet u v d dL dN) U Y P =
      dL * normSq (Y 0) + (dN+6*U.ρ*d)*normSq (Y 1) + correctionCost u v U.ρ Y P := by
  simp [modelBulk,Fin.sum_univ_four,conformalJet,WeightJet.model,
    WeightJet.derivative,Polar.radial,secondSlot,correctionCost]
  linear_combination -(2*(u+v)*(normSq (Y 1)+2*normSq (Y 2)+normSq (Y 3))) * hr

theorem conformal_vFlux (u v d : ℝ) (Y : Pack) :
    vFlux (conformal u v d) Y =
      (u^2+d)*normSq (Y 0) + (2*u^2+v^2)*normSq (Y 1) +
      (u^2+2*v^2)*normSq (Y 2) + v^2*normSq (Y 3) := by
  rw [vFlux_eq]
  rfl

theorem conformal_uFlux (u v d : ℝ) (Y : Pack) (P : ℂ) :
    uFlux (conformal u v d) Y P =
      (u^2+d)*normSq (Y 1) + (2*u^2+v^2)*normSq (Y 2-P) +
      (u^2+2*v^2)*normSq (Y 3) + v^2*normSq (Y 4) := by
  rw [uFlux_eq]
  rfl

theorem unmodified_bulk (u v : ℝ) (U : Polar) (hr : (v-u)*U.ρ = 1) (Y : Pack) :
    modelBulk (conformalJet u v 0 0 0) U Y 0 = 0 := by
  rw [conformal_bulk u v 0 0 0 U hr]
  simp [correctionCost]

def WeightJet.rescale (K : WeightJet) (c cL cN : ℝ) : WeightJet :=
  ⟨c*K.value, c*K.L+cL*K.value, c*K.N+cN*K.value, c*K.e₁,c*K.e₂⟩

theorem rescale_bulk (K : Slot → WeightJet) (c cL cN : ℝ) (U : Polar) (Y : Pack) (P : ℂ) :
    modelBulk (fun i => (K i).rescale c cL cN) U Y P =
      c * modelBulk K U Y P + cL * vFlux (fun i => (K i).value) Y +
      cN * uFlux (fun i => (K i).value) Y P := by
  unfold modelBulk vFlux uFlux
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [WeightJet.model,WeightJet.derivative,WeightJet.rescale]
  ring

/-- The multiplier H/v and the altered conformal weight are combined
by a product rule, keeping all errors from the changed entry. -/
theorem normalized_bulk (u v d dL dN c cL cN : ℝ) (U : Polar) (hr : (v-u)*U.ρ = 1)
    (Y : Pack) (P : ℂ) :
    modelBulk (fun i => (conformalJet u v d dL dN i).rescale c cL cN) U Y P =
      c * (dL * normSq (Y 0) + (dN+6*U.ρ*d)*normSq (Y 1) + correctionCost u v U.ρ Y P) +
      cL * vFlux (conformal u v d) Y + cN * uFlux (conformal u v d) Y P := by
  rw [rescale_bulk,conformal_bulk u v d dL dN U hr]
  have he : (fun i => (conformalJet u v d dL dN i).value) = conformal u v d := by
    funext i
    fin_cases i <;> rfl
  rw [he]

end Vacuum.Geometry.Spin
