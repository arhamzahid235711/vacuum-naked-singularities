module

public import Vacuum.Global.EuclideanDivergence

/-!
# Current for a collection of first-order errors

The current contains the transport energy along U and the Maxwell
energy and flux of each curvature two-form along a moving frame.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p U : Vec} {F : Vec → Matrix4} {q : Field}
  {a : ι → Vec → ℝ} {Q : κ → Field}

def fieldCurrent (F : Vec → Matrix4) (q : Field) (x : Vec) : Vec :=
  fieldEnergy q x • column F 0 x +
    ∑ i : Fin 3, flux q i x • column F i.succ x

def current (U : Vec) (F : Vec → Matrix4) (a : ι → Vec → ℝ) (Q : κ → Field) (x : Vec) :=
  transportEnergy a x • U + ∑ k, fieldCurrent F (Q k) x

theorem fieldCurrent_c1 (hf : ContDiffAt ℝ 1 F p)
    (hq : ∀ i j, ContDiffAt ℝ 1 (q i j) p) : ContDiffAt ℝ 1 (fieldCurrent F q) p := by
  have ht (i : Fin 3) : ContDiffAt ℝ 1 (fun x => flux q i x • column F i.succ x) p :=
    (flux_c1 i hq).smul (column_c1 hf _)
  exact ((field_c1 hq).smul (column_c1 hf 0)).add (ContDiffAt.sum fun i _ => ht i)

theorem fieldCurrent_div (hf : ContDiffAt ℝ 1 F p)
    (hq : ∀ i j, ContDiffAt ℝ 1 (q i j) p) :
    divergence (fieldCurrent F q) p =
      fieldRate F q p + fieldEnergy q p * divergence (column F 0) p +
        ∑ i : Fin 3, flux q i p * divergence (column F i.succ) p := by
  have ht (i : Fin 3) : ContDiffAt ℝ 1 (fun x => flux q i x • column F i.succ x) p :=
    (flux_c1 i hq).smul (column_c1 hf _)
  have he : ContDiffAt ℝ 1 (fun x => fieldEnergy q x • column F 0 x) p :=
    (field_c1 hq).smul (column_c1 hf 0)
  have hs := ContDiffAt.sum (s := Finset.univ) fun i _ => ht i
  unfold fieldCurrent fieldRate direction
  rw [divergence_add he hs,divergence_sum ht,divergence_smul (field_c1 hq) (column_c1 hf 0)]
  simp only [divergence_smul (flux_c1 _ hq) (column_c1 hf _),Finset.sum_add_distrib]
  abel

theorem current_c1 (U : Vec) (hf : ContDiffAt ℝ 1 F p)
    (ha : ∀ i, ContDiffAt ℝ 1 (a i) p) (hq : ∀ k i j, ContDiffAt ℝ 1 (Q k i j) p) :
    ContDiffAt ℝ 1 (current U F a Q) p := by
  have h₁ : ContDiffAt ℝ 1 (fun x => transportEnergy a x • U) p :=
    (transport_c1 ha).smul contDiffAt_const
  exact h₁.add (ContDiffAt.sum fun k _ => fieldCurrent_c1 hf (hq k))

theorem current_div (U : Vec) (hf : ContDiffAt ℝ 1 F p)
    (ha : ∀ i, ContDiffAt ℝ 1 (a i) p) (hq : ∀ k i j, ContDiffAt ℝ 1 (Q k i j) p) :
    divergence (current U F a Q) p =
      D U (transportEnergy a) p + ∑ k, divergence (fieldCurrent F (Q k)) p := by
  have h₁ : ContDiffAt ℝ 1 (fun x => transportEnergy a x • U) p :=
    (transport_c1 ha).smul contDiffAt_const
  have h₂ k := fieldCurrent_c1 hf (hq k)
  have h₃ := ContDiffAt.sum (s := Finset.univ) fun k _ => h₂ k
  unfold current
  rw [divergence_add h₁ h₃,divergence_sum h₂,divergence_smul (transport_c1 ha) contDiffAt_const,
    divergence_const,mul_zero,zero_add]

theorem current_pair (U : Vec) (F : Vec → Matrix4) (a : ι → Vec → ℝ) (Q : κ → Field)
    (L : Vec → ℝ) (x : Vec) :
    D (current U F a Q x) L x =
      transportEnergy a x * D U L x + waveEnergy Q x * D (column F 0 x) L x +
      ∑ k, ∑ i : Fin 3, flux (Q k) i x * D (column F i.succ x) L x := by
  simp only [current,fieldCurrent,waveEnergy,D_vector_add,D_vector_sum,D_vector_smul,
    Finset.sum_add_distrib,Finset.sum_mul]
  abel

end Vacuum.Global.Restart
