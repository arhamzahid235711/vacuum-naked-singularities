module

public import Vacuum.Global.FieldAlgebra

/-!
# Differential balance identity for a single curvature two-form

The only hypotheses here are C¹ regularity and antisymmetry.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

variable {p : Vec} {q : Field} {ι : Type*} [Fintype ι]
  {a : ι → Vec → ℝ} {f g : Vec → ℝ}

def flux (q : Field) (i : Fin 3) (x : Vec) : ℝ :=
  (-4) * ∑ j : Fin 3, q 0 j.succ x * q i.succ j.succ x

def fieldRate (F : Vec → Matrix4) (q : Field) (x : Vec) : ℝ :=
  direction F 0 (fieldEnergy q) x +
    ∑ i : Fin 3, direction F i.succ (flux q i) x

theorem D_product (v : Vec) (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p) :
    D v (fun x => f x * g x) p = f p * D v g p + D v f p * g p :=
  D_smul v (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)

theorem D_square (v : Vec) (hf : ContDiffAt ℝ 1 f p) :
    D v (fun x => f x ^ 2) p = 2 * (f p * D v f p) := by
  simp only [sq]
  rw [D_product v hf hf]
  ring

theorem D_total {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ι → Vec → E} (v : Vec) (h : ∀ i, ContDiffAt ℝ 1 (T i) p) :
    D v (fun x => ∑ i, T i x) p = ∑ i, D v (T i) p :=
  D_sum v fun i _ => (h i).differentiableAt one_ne_zero

theorem D_transportEnergy (v : Vec) (h : ∀ i, ContDiffAt ℝ 1 (a i) p) :
    D v (transportEnergy a) p = 2 * ∑ i, a i p * D v (a i) p := by
  have ht (i) : ContDiffAt ℝ 1 (fun x => a i x ^ 2) p := (h i).pow 2
  unfold transportEnergy
  rw [D_total _ ht,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => D_square _ (h i)

theorem transport_c1 (h : ∀ i, ContDiffAt ℝ 1 (a i) p) :
    ContDiffAt ℝ 1 (transportEnergy a) p :=
  ContDiffAt.sum fun i _ => (h i).pow 2

theorem field_c1 (h : ∀ i j, ContDiffAt ℝ 1 (q i j) p) :
    ContDiffAt ℝ 1 (fieldEnergy q) p :=
  ContDiffAt.sum fun i _ => transport_c1 (h i)

theorem D_field (v : Vec) (h : ∀ i j, ContDiffAt ℝ 1 (q i j) p) :
    D v (fieldEnergy q) p = 2 * ∑ i, ∑ j, q i j p * D v (q i j) p := by
  change D v (fun x => ∑ i, transportEnergy (q i) x) p = _
  rw [D_total _ (fun i => transport_c1 (h i)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => D_transportEnergy _ (h i)

theorem flux_c1 (i : Fin 3) (h : ∀ i j, ContDiffAt ℝ 1 (q i j) p) :
    ContDiffAt ℝ 1 (flux q i) p :=
  contDiffAt_const.mul (ContDiffAt.sum fun _ _ => (h _ _).mul (h _ _))

theorem D_flux (i : Fin 3) (v : Vec) (h : ∀ i j, ContDiffAt ℝ 1 (q i j) p) :
    D v (flux q i) p =
      (-4) * ∑ j : Fin 3, (q 0 j.succ p * D v (q i.succ j.succ) p +
        D v (q 0 j.succ) p * q i.succ j.succ p) := by
  have hq (j : Fin 3) := (h 0 j.succ).mul (h i.succ j.succ)
  have ht := ContDiffAt.sum (s := Finset.univ) (fun j _ => hq j)
  have he := D_product v (contDiffAt_const (c := (-4:ℝ))) ht
  rw [D_const,zero_mul,add_zero,D_total v hq] at he
  refine he.trans (congrArg _ ?_)
  exact Finset.sum_congr rfl fun _ _ => D_product _ (h _ _) (h _ _)

theorem Alternating.directional (h : Alternating q) (F : Vec → Matrix4) (v i j : Fin 4) :
    direction F v (q i j) p = -direction F v (q j i) p := by
  rw [direction,direction,D,D,show q i j = fun x => -q j i x from funext (h i j),
    fderiv_fun_neg,neg_apply]

theorem field_identity (F : Vec → Matrix4) (h : ∀ i j, ContDiffAt ℝ 1 (q i j) p)
    (ha : Alternating q) :
    fieldRate F q p =
      4 * (∑ j : Fin 3, q 0 j.succ p * electric F q j p) +
      2 * (∑ i : Fin 3, ∑ j : Fin 3, q i.succ j.succ p * magnetic F q i j p) := by
  unfold fieldRate direction
  simp only [D_field _ h,D_flux _ _ h]
  exact field_balance (fun i j => q i j p) (fun v i j => direction F v (q i j) p)
    (fun i j => ha i j p) (fun v i j => ha.directional F v i j)

end Vacuum.Global.Restart
