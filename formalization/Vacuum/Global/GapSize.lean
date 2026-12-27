module

public import Vacuum.Global.GapOrder

/-!
# Component energies

The curvature energy sums over all ordered frame pairs, including
both orders. This convention fixes the factor 4 in the spatial flux.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

abbrev Field := Fin 4 → Fin 4 → Vec → ℝ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def transportEnergy (a : ι → Vec → ℝ) (x : Vec) := ∑ i, a i x ^ 2

def fieldEnergy (q : Field) (x : Vec) := ∑ i, ∑ j, q i j x ^ 2

def waveEnergy (Q : κ → Field) (x : Vec) := ∑ k, fieldEnergy (Q k) x

def energy (a : ι → Vec → ℝ) (Q : κ → Field) (x : Vec) :=
  transportEnergy a x + waveEnergy Q x

def size (a : ι → Vec → ℝ) (Q : κ → Field) (x : Vec) := Real.sqrt (energy a Q x)

section Sizes
variable (a : ι → Vec → ℝ) (Q : κ → Field) (q : Field) (p x : Vec)

theorem transportEnergy_nonneg : 0 ≤ transportEnergy a x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fieldEnergy_nonneg : 0 ≤ fieldEnergy q x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem waveEnergy_nonneg : 0 ≤ waveEnergy Q x :=
  Finset.sum_nonneg fun _ _ => fieldEnergy_nonneg _ _

theorem energy_nonneg : 0 ≤ energy a Q x :=
  add_nonneg (transportEnergy_nonneg _ _) (waveEnergy_nonneg _ _)

theorem transportEnergy_le : transportEnergy a x ≤ energy a Q x :=
  le_add_of_nonneg_right (waveEnergy_nonneg _ _)

theorem waveEnergy_le : waveEnergy Q x ≤ energy a Q x :=
  le_add_of_nonneg_left (transportEnergy_nonneg _ _)

theorem transport_le (i) : a i x ^ 2 ≤ energy a Q x :=
  (Finset.single_le_sum (f := fun j => a j x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (transportEnergy_le a Q x)

theorem wave_le (k i j) : Q k i j x ^ 2 ≤ energy a Q x := by
  have h₁ : Q k i j x ^ 2 ≤ ∑ j, Q k i j x ^ 2 :=
    Finset.single_le_sum (f := fun j => Q k i j x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  have h₂ : (∑ j, Q k i j x ^ 2) ≤ fieldEnergy (Q k) x :=
    Finset.single_le_sum (f := fun i => ∑ j, Q k i j x ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h₃ : fieldEnergy (Q k) x ≤ waveEnergy Q x :=
    Finset.single_le_sum (f := fun k => fieldEnergy (Q k) x)
      (fun _ _ => fieldEnergy_nonneg _ _) (Finset.mem_univ k)
  exact h₁.trans (h₂.trans (h₃.trans (waveEnergy_le a Q x)))

theorem transportO (i) : a i =O[𝓝 p] size a Q := squareO fun x => transport_le _ _ x i

theorem waveO (k i j) : Q k i j =O[𝓝 p] size a Q := squareO fun x => wave_le _ _ x k i j

end Sizes

/-- Coordinates of the two transported errors. -/
abbrev Components := Pairs ⊕ (Pairs × Fin 4)

structure Comparison where
  M : Lorentz
  N : Lorentz
  Φ : Vec → Vec
  J : Vec → Matrix4
  F : Vec → Matrix4
  U : Vec

namespace Comparison
variable (C : Comparison) (p x : Vec)

def a : Components → Vec → ℝ
  | .inl (i,j),x => firstGap C.Φ C.J (axis i) x j
  | .inr ((i,l),j),x => secondGap C.M C.N C.Φ C.J (axis i) (axis l) x j

def e := column C.F

def q (k : Pairs) : Field := fun i j =>
  movingGap C.M C.N C.Φ C.J (C.e i) (C.e j) (C.e k.1) (C.e k.2)

def R := size C.a C.q

def A (v : Vec) := firstGap C.Φ C.J v

def K (v z : Vec) := secondGap C.M C.N C.Φ C.J v z

def Q := tensorGap C.M C.N C.Φ C.J

theorem firstO (i) : C.A (axis i) =O[𝓝 p] C.R :=
  isBigO_pi.mpr fun j => transportO C.a C.q p (.inl (i,j))

theorem secondO (i l) : C.K (axis i) (axis l) =O[𝓝 p] C.R :=
  isBigO_pi.mpr fun j => transportO C.a C.q p (.inr ((i,l),j))

theorem qO (i j k l) :
    (fun x => C.Q x (C.e i x) (C.e j x) (C.e k x) (C.e l x)) =O[𝓝 p] C.R :=
  waveO C.a C.q p (k,l) i j

theorem first_zero (hx : energy C.a C.q x = 0) : fderiv ℝ C.Φ x = C.J x := by
  have h (i : Fin 4) : fderiv ℝ C.Φ x (axis i) = C.J x (axis i) := by
    apply sub_eq_zero.mp
    funext j
    have he := transport_le C.a C.q x (.inl (i,j))
    rw [hx] at he
    exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))
  ext1 v
  rw [← vec_expand v]
  simp only [map_sum,map_smul,h]

structure Local (p : Vec) : Prop where
  gauge : ∀ᶠ x in 𝓝 p, Gauge C.M C.N C.Φ C.J C.U x
  regular : ContDiffAt ℝ 1 C.F p
  frame : ∀ᶠ x in 𝓝 p, Frame C.M x (C.F x)

end Comparison
end Vacuum.Global.Restart
