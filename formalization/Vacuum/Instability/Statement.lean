module

public import Vacuum.Instability.Trials

/-!
# Proposed Theorem 2.3

This is a proposition, not a proof. All objects, including the
full comparison class, refer to physical metrics. The two exact
prescriptions have separate existential witnesses. The repair
quantifier is inside the choice of the entire marked design.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Raw
variable (R : Raw)

def controlled (a C : ℝ) (n : ℕ) :=
  (∀ v ∈ Icc (a/2) 2, ContDiffAt ℝ n R.multiplier v) ∧
    ∀ j, let o := pole j
         let K := Icc (a/2) 2 ×ˢ disk
         cnOn n C (fun p : Pars => (R.Θ p.1 (skyChart o p.2)).val - o.sky p.2) K ∧
         cnOn n C (fun p : Pars => ((R.Θ p.1).symm (skyChart o p.2)).val - o.sky p.2) K ∧
         cnOn n C (fun p : Pars => R.l p.1 (skyChart o p.2) - 1) K ∧
         cnOn n C (fun p : Pars => R.b p.1 (skyChart o p.2)) K ∧
         cnOn n C (fun p : Pars => (R.multiplier p.1)^2 • R.h p.1 o p.2 -
           (p.1 + rStar a)^2 • round p.2) K

end Raw

namespace Options
variable {O : Orders} (J : Options O)

def application (I : InteriorInput) (F : Sky ≃ₜ Sky) (εSR C L : ℝ) :=
  let a := J.a₀
  let ε := J.S.d * εSR
  ∃ (W : Auxiliary) (R : Raw) (D : Design),
    W.realization I a O.sheets ∧ R.overlap W F a ∧ R.realizes D a ∧ R.terminal a ∧
    R.controlled a (C*ε) O.angular ∧
    D.retained I W a (upper a) (C*ε) O.sheets ∧
    D.instability I W a ε O.n O.N ∧
    ∀ D' : Design,
      (D'.retained I W a L (C*ε) 87 → D'.instability I W a ε 8 O.N) ∧
      (D'.retained I W a L (C*ε) O.sheets → D'.instability I W a ε O.n O.N)

def constructs (C εSR : ℝ) :=
  ∀ i : Prescription, ∃ I F, J.direct i I F C εSR ∧
    J.application I F εSR C (upper J.a₀)

def suppliedApplication (B C L εSR : ℝ) :=
  ∀ (i : Prescription) I F, J.supplied i I F B εSR → J.application I F εSR C L

end Options

/-- Full research target. No PDE existence assertion, choice of
marked reference or solvability condition is an input. -/
def Principal : Prop :=
  ∀ O : Orders, ∃ J : Options O,
    (∃ C > (0:ℝ), ∀ᶠ εSR in small, J.constructs C εSR) ∧
    (∀ B > (0:ℝ), ∀ L > (0:ℝ), ∃ C ≥ B,
      ∀ᶠ εSR in small, J.suppliedApplication B C L εSR)

end Vacuum.Instability
