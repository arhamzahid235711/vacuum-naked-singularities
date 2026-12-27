module

public import Vacuum.Geometry.PolarTerms
import Mathlib.Tactic.Ring

/-!
Sum the four weighted currents. The slots W₂−P and W₂ occur in
different pairs. The divergence involves no implicit merging of these
slots at any stage, including the product rule for the weights.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

namespace Lorentz

variable (M : Lorentz) {x : Vec}

theorem div_sum {ι : Type*} {s : Finset ι} {X : ι → Vec → Vec}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (X i) x) :
    M.divergence (fun y => ∑ i ∈ s, X i y) x = ∑ i ∈ s, M.divergence (X i) x := by
  have he (v : Vec) :
      M.cov id v (fun y => ∑ i ∈ s, X i y) x = ∑ i ∈ s, M.cov id v (X i) x := by
    simp only [cov,D_sum _ h,map_sum,Finset.sum_add_distrib]
  unfold divergence
  simp only [he,Finset.sum_apply]
  rw [Finset.sum_comm]

end Lorentz

namespace Spin

open Complex

abbrev Weights := Slot → ℝ

def left (Y : Vec → Pack) (i : Slot) (x : Vec) : ℂ := Y x i.castSucc

def right (Y : Vec → Pack) (P : Vec → ℂ) (i : Slot) (x : Vec) : ℂ :=
  Y x i.succ - if i = 1 then P x else 0

def weighted (E : Tetrad) (k : Vec → Weights) (Y : Vec → Pack) (P : Vec → ℂ) (x : Vec) : Vec :=
  ∑ i, k x i • pairCurrent E (left Y i) (right Y P i) x

/-- A weight and its derivatives in the four frame directions. -/
structure WeightJet where
  value : ℝ
  L : ℝ
  N : ℝ
  e₁ : ℝ
  e₂ : ℝ

def jet (E : Tetrad) (k : Vec → Weights) (x : Vec) (i : Slot) : WeightJet :=
  ⟨k x i, D (E 1 x) (fun y => k y i) x, D (E 0 x) (fun y => k y i) x,
    D (E 2 x) (fun y => k y i) x, D (E 3 x) (fun y => k y i) x⟩

def WeightJet.derivative (K : WeightJet) (a b : ℂ) : ℝ :=
  K.L * normSq a + K.N * normSq b + K.e₁ * side₁ a b + K.e₂ * side₂ a b

def WeightJet.model (K : WeightJet) (U : Polar) (i : Slot) (a b : ℂ) : ℝ :=
  K.value * U.radial i a b + K.derivative a b

def secondSlot (Y : Pack) (P : ℂ) (i : Slot) : ℂ := Y i.succ - if i = 1 then P else 0

def modelBulk (K : Slot → WeightJet) (U : Polar) (Y : Pack) (P : ℂ) : ℝ :=
  ∑ i, (K i).model U i (Y i.castSucc) (secondSlot Y P i)

def residualBulk (M : Lorentz) (E : Tetrad) (x : Vec) (U : Polar)
    (k : Weights) (Y : Pack) (P : ℂ) (p q : Slot → ℂ) : ℝ :=
  ∑ i, k i * pairError M E x U i (Y i.castSucc) (secondSlot Y P i) (p i) (q i)

variable {M : Lorentz} {E : Tetrad} {x : Vec} {U : Polar} {k : Vec → Weights}
  {Y : Vec → Pack} {P : Vec → ℂ}

theorem right_diff (hy : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hp : DifferentiableAt ℝ P x) (i : Slot) :
    DifferentiableAt ℝ (right Y P i) x := by
  unfold right
  by_cases hi : i = 1
  · simp [hi]
    exact (hy _).fun_sub hp
  · simp [hi]
    exact hy _

theorem jet_apply {f g : Vec → ℂ} (E : Tetrad) (k : Vec → Weights) (x : Vec) (i : Slot) :
    D (pairCurrent E f g x) (fun y => k y i) x =
      (jet E k x i).derivative (f x) (g x) := by
  simp only [jet,WeightJet.derivative,pairCurrent,D,map_add,map_smul,smul_eq_mul]
  ring

theorem FrameAt.weighted_diff (h : FrameAt M E x)
    (hk : ∀ i, DifferentiableAt ℝ (fun y => k y i) x)
    (hy : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hp : DifferentiableAt ℝ P x) :
    DifferentiableAt ℝ (weighted E k Y P) x :=
  DifferentiableAt.fun_sum fun i _ =>
    (hk i).fun_smul (h.current_diff (hy _) (right_diff hy hp i))

/-- Exact geometric bulk, split into model terms with physical weight
derivatives, and errors in the frame and in the two equations. -/
theorem FrameAt.weighted_divergence (h : FrameAt M E x)
    (hk : ∀ i, DifferentiableAt ℝ (fun y => k y i) x)
    (hy : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hp : DifferentiableAt ℝ P x) (U : Polar) (p q : Slot → ℂ)
    (hl : ∀ i, principalL E (left Y i) (right Y P i) x = p i)
    (hn : ∀ i, principalN E (left Y i) (right Y P i) x = q i) :
    M.divergence (weighted E k Y P) x =
      modelBulk (jet E k x) U (Y x) (P x) +
        residualBulk M E x U (k x) (Y x) (P x) p q := by
  have ha (i : Slot) : DifferentiableAt ℝ (left Y i) x := hy _
  have hb := right_diff hy hp
  have hd (i : Slot) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => k y i • pairCurrent E (left Y i) (right Y P i) y) x :=
    (hk i).fun_smul (h.current_diff (ha i) (hb i))
  unfold weighted modelBulk residualBulk
  rw [M.div_sum hd,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [M.div_weight (hk i) (h.current_diff (ha i) (hb i)),jet_apply,
    h.polar_split (ha i) (hb i) U i,hl,hn,WeightJet.model]
  change k x i * (_ + _) + _ = k x i * U.radial i (left Y i x) (right Y P i x) + _ +
    k x i * pairError M E x U i (left Y i x) (right Y P i x) (p i) (q i)
  unfold left right secondSlot
  ring

end Spin
end Vacuum.Geometry
