module

public import Vacuum.Instability.Approximation

/-!
# The two applications and the quantified orders

The controls are fixed outside the amplitude limit. Supplied inputs
have only the first projection condition starting at degree two,
or a conformal chart satisfying the prescribed curl. No assumption
of an exterior spacetime or a regular-vertex development is made.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Instability
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

open Fixed

inductive Prescription
  | marked
  | conformal

structure Orders where
  n : ℕ
  N : ℕ
  N₀ : ℕ
  angular : ℕ
  cutoff : ℕ
  δ : ℝ
  large : 8 ≤ n ∧ 8 ≤ N ∧ 8 ≤ N₀ ∧ 8 ≤ angular ∧ 2 ≤ cutoff
  loss : 0 < δ ∧ δ < 1

def Orders.sheets (O : Orders) :=
  max 90 (max (24*(O.n+20)+100) (O.angular+4))

structure Options (O : Orders) where
  S : Seed
  sameCutoff : S.l = O.cutoff
  a₀ : ℝ
  old : 0 < a₀ ∧ a₀ < 1/100
  N₁ : ℕ
  K : ℕ
  reserve : 4*(K+20) ≤ 3*N₁/4 ∧ O.sheets + O.N + O.N₀ + 600 ≤ K
  small : S.allowed N₁
  width : S.γ < 1/8
  p₀ : ℝ
  rates : 0 < p₀ ∧ p₀ < 1

def symmetric (I : InteriorInput) :=
  ∀ v ∈ Ioo (-1:ℝ) 0, ∃ q X, (values I.A (-1) v).represents q X ∧
    (∀ t ∈ Zonal.strip, q.E (-t) = q.E t ∧ q.G (-t) = q.G t ∧
      q.H (-t) = q.H t ∧ X.P (-t) = -X.P t ∧ X.b (-t) = -X.b t) ∧
    ∀ t ∈ Zonal.strip, ∀ φ, I.m north v (longitude t φ) = I.m north v (longitude (-t) 0)

variable {O : Orders} (J : Options O)

def Options.usable := 3*J.N₁/4 - 5

def Options.supplied (i : Prescription) (I : InteriorInput) (F : Sky ≃ₜ Sky)
    (C εSR : ℝ) :=
  let d := C * (J.S.d * εSR)
  (∃ b : Losses, b.p < J.p₀ ∧ I.measured J.usable b εSR d) ∧
  (∃ q X, I.trace.represents q X) ∧
  match i with
  | .marked => F = Homeomorph.refl Sky ∧ J.S.inMarking I.trace εSR
  | .conformal => ∃ B, B.valid J.K ∧ Change I.trace B F J.K d ∧ J.S.byCurl B εSR

def Options.direct (i : Prescription) (I : InteriorInput) (F : Sky ≃ₜ Sky)
    (C εSR : ℝ) :=
  J.supplied i I F C εSR ∧ symmetric I ∧
  (0 < I.κ ∧ I.κ < 1/2) ∧ J.S.induced I.trace J.N₁ εSR ∧
  match i with
  | .marked => J.S.inMarking I.trace εSR
  | .conformal => ∃ B, B.valid J.K ∧ Change I.trace B F J.K (C*(J.S.d*εSR)) ∧
      J.S.normalized B I.κ εSR O.δ C O.N₀

end Vacuum.Instability
