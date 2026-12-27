module

public import Vacuum.Geometry.OrderRestriction
import Mathlib.Tactic.Ring

/-!
All generator words of length at most n, with multiplicity of the
ordered generators. The real vector field is the sum of the actual
physical commuted currents. Both characteristic fluxes are computed
for that very same vector field.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

abbrev Index := List (Fin 7)

def through : ℕ → Finset Index
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun i => (through n).image (i :: ·))

def modes (I : Index) := I.map basisMode

theorem mem_through (n : ℕ) (I : Index) : I ∈ through n ↔ I.length ≤ n := by
  induction n generalizing I with
  | zero => simp [through]
  | succ n ih =>
    cases I with
    | nil => simp [through]
    | cons i I => simp [through,ih]

theorem modes_le {n : ℕ} {I : Index} (h : I ∈ through n) : (modes I).length ≤ n := by
  simpa [modes] using (mem_through _ _).mp h

def hierarchy (n : ℕ) (C : Cutoff) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  ∑ I ∈ through n, wordCurrent (modes I) C M E x

def hierarchyDensity (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  ∑ I ∈ through n, wordDensity (modes I) M E x

def vHierarchy (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  ∑ I ∈ through n, vDensity (x 0/x 1) (curvatureWord (modes I) M E x)

def uHierarchy (n : ℕ) (M : Lorentz) (E : Tetrad) (x : Vec) :=
  ∑ I ∈ through n, uDensity (curvatureWord (modes I) M E x) (correctionWord (modes I) M E x)

variable {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {J : List Mode}

theorem ClassicalAt.word_diff (h : ClassicalAt M E J.length x) (C : Cutoff) :
    DifferentiableAt ℝ (wordCurrent J C M E) x :=
  h.weighted_diff ((h.chart h.off).weight_diff C)
    (differentiableAt_pi.mp h.curvature_diff) h.correction_diff

theorem ClassicalAt.hierarchy_diff (h : ClassicalAt M E n x) (C : Cutoff) :
    DifferentiableAt ℝ (hierarchy n C M E) x :=
  DifferentiableAt.fun_sum fun _ hi => (h.weaken (modes_le hi)).word_diff C

theorem ClassicalAt.hierarchy_div (h : ClassicalAt M E n x) (C : Cutoff) :
    M.divergence (hierarchy n C M E) x =
      ∑ I ∈ through n, M.divergence (wordCurrent (modes I) C M E) x :=
  M.div_sum (X:=fun I => wordCurrent (modes I) C M E)
    (fun _ hi => (h.weaken (modes_le hi)).word_diff C)

theorem hierarchical_v (h : ChartAt M E (coord 0) (coord 1) x) (C : Cutoff) (n : ℕ) :
    x 1 * (C.μ/2 * vHierarchy n M E x) ≤ hierarchy n C M E x 1 ∧
    hierarchy n C M E x 1 ≤ x 1 * (4 * vHierarchy n M E x) := by
  have he (I : Index) := C.vFlux_bound h
    (curvatureWord (modes I) M E) (correctionWord (modes I) M E)
  simp only [D,ContinuousLinearMap.fderiv,coord_apply] at he
  simp only [vHierarchy,hierarchy,Finset.mul_sum,Finset.sum_apply]
  exact ⟨Finset.sum_le_sum (fun I _ => (he I).1),Finset.sum_le_sum (fun I _ => (he I).2)⟩

theorem hierarchical_u (h : FrontAt M E x) (C : Cutoff) (n : ℕ) :
    hierarchy n C M E x 0 = x 1 * uHierarchy n M E x := by
  rw [hierarchy,Finset.sum_apply,uHierarchy,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ =>
    C.uFlux_front h (show coord 0 x = 0 from h.front) (coord 1) _ _

end Vacuum.Geometry.Spin.Spherical.Calc
