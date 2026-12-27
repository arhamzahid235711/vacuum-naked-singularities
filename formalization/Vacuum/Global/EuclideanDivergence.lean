module

public import Vacuum.Global.FieldBalance

/-!
# Coordinate divergence for the local current

The divergence here is the ordinary Euclidean one. No connection or
metric volume element appears in the box integration.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

def divergence (P : Vec → Vec) (x : Vec) : ℝ := ∑ i, D (axis i) P x i

variable {p : Vec} {P Q : Vec → Vec} {f : Vec → ℝ}
  {ι : Type*} [Fintype ι] {B : ι → Vec → Vec}

theorem divergence_cont (h : ContDiffAt ℝ 1 P p) : ContinuousAt (divergence P) p := by
  apply tendsto_finsetSum (f := fun i x => D (axis i) P x i) Finset.univ
  intro i _
  have hd := D_cont (X := id) h continuousAt_id (continuousAt_const (y := axis i))
  exact ((continuous_apply i).continuousAt.comp hd).tendsto

theorem divergence_add (h : ContDiffAt ℝ 1 P p) (g : ContDiffAt ℝ 1 Q p) :
    divergence (fun y => P y + Q y) p = divergence P p + divergence Q p := by
  simp only [divergence,D_add _ (h.differentiableAt one_ne_zero)
    (g.differentiableAt one_ne_zero),Pi.add_apply,Finset.sum_add_distrib]

theorem divergence_sum (h : ∀ i, ContDiffAt ℝ 1 (B i) p) :
    divergence (fun y => ∑ i, B i y) p = ∑ i, divergence (B i) p := by
  simp only [divergence,D_total _ h,Finset.sum_apply]
  rw [Finset.sum_comm]

theorem divergence_smul (hf : ContDiffAt ℝ 1 f p) (h : ContDiffAt ℝ 1 P p) :
    divergence (fun y => f y • P y) p = f p * divergence P p + D (P p) f p := by
  have he : ∑ i, D (axis i) f p * P p i = D (P p) f p := by
    simpa only [D,map_sum,map_smul,smul_eq_mul,mul_comm] using
      (congrArg (fderiv ℝ f p) (vec_expand (P p)))
  simp only [divergence,D_smul _ (hf.differentiableAt one_ne_zero)
    (h.differentiableAt one_ne_zero),Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,he]

theorem divergence_const (U : Vec) : divergence (fun _ => U) p = 0 := by
  simp [divergence]

theorem D_expand (p : Vec) (f : Vec → ℝ) (V : Vec) :
    D V f p = ∑ i, V i * D (axis i) f p := by
  simpa only [D,map_sum,map_smul,smul_eq_mul] using
    (congrArg (fderiv ℝ f p) (vec_expand V)).symm

theorem D_vector_sum (p : Vec) (f : Vec → ℝ) (V : ι → Vec) :
    D (∑ i, V i) f p = ∑ i, D (V i) f p := map_sum _ _ _

theorem D_vector_add (p : Vec) (f : Vec → ℝ) (A B : Vec) :
    D (A+B) f p = D A f p + D B f p := map_add _ _ _

theorem D_vector_smul (p : Vec) (f : Vec → ℝ) (r : ℝ) (V : Vec) :
    D (r • V) f p = r * D V f p := map_smul _ _ _

end Vacuum.Global.Restart
