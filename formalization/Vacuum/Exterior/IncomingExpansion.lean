module

public import Vacuum.Exterior.IncomingTrace
public import Vacuum.Exterior.TwistCurl

/-!
Trace and shear coefficients in incoming Raychaudhuri
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Incoming
open Vacuum.Instability

variable {g : Angular.Two} {b : Angular.One} {y : Label}

def θ (g : Angular.Two) (b : Angular.One) (y : Label) := -2 + Angular.divV g b y

theorem square_trace {S : Angular.Two} (hg : (g y).PosDef) (hS : (S y).transpose = S y) :
    Angular.contract g S S y = (((g y)⁻¹ * S y)^2).trace := by
  have he : (g y)⁻¹ 1 0 = (g y)⁻¹ 0 1 :=
    congrArg (fun H : Screen => H 0 1) (Sheet.trans _ hg.inv)
  have hs : S y 1 0 = S y 0 1 := congrArg (fun H : Screen => H 0 1) hS
  simp only [Angular.contract,pow_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,he,hs]
  ring

theorem symmetric_strain (hg : ∀ z, (g z).PosDef) (b : Angular.One) (y : Label) :
    (Angular.deformation g b y).transpose = Angular.deformation g b y := by
  have he : (Angular.lie b g y).transpose = Angular.lie b g y :=
    (Front.mk g b 0 0 0).lie_sym (fun z => Sheet.trans _ (hg z))
  rw [Angular.deformation,Matrix.transpose_sub,Matrix.transpose_smul,he,Sheet.trans _ (hg y)]

theorem raised_face (hg : (g y).PosDef) (b : Angular.One) :
    (g y)⁻¹ * face g b y = (θ g b y/2) • (1:Screen) +
      (1/2:ℝ) • ((g y)⁻¹ * Angular.deformation g b y) := by
  rw [face,Angular.deformation,mul_add,mul_neg,Matrix.mul_smul,mul_sub,Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hg.det_pos.ne'),θ]
  module

theorem face_trace (hg : ∀ z, (g z).PosDef) (hd : DifferentiableAt ℝ g y)
    (b : Angular.One) : ((g y)⁻¹ * face g b y).trace = θ g b y := by
  have ht : ((g y)⁻¹ * Angular.deformation g b y).trace = 0 :=
    (Front.mk g b 0 0 0).shear_trace hg hd
  rw [raised_face (hg y),Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,ht,
    Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul,smul_eq_mul]
  ring

theorem face_square (hg : ∀ z, (g z).PosDef) (hd : DifferentiableAt ℝ g y)
    (b : Angular.One) :
    (((g y)⁻¹ * face g b y)^2).trace = θ g b y ^ 2 / 2 + Latitude.strain g b y / 4 := by
  have ht : ((g y)⁻¹ * Angular.deformation g b y).trace = 0 :=
    (Front.mk g b 0 0 0).shear_trace hg hd
  rw [Latitude.strain,square_trace (hg y) (symmetric_strain hg b y),raised_face (hg y)]
  simp only [pow_two,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,
    Matrix.trace_add,Matrix.trace_smul,ht,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul]
  ring


variable {I : InteriorInput} {ε p m : ℝ} {j : Bool} {M : Lorentz}

def mixed (I : InteriorInput) (o : Sky) (M : Lorentz) (v : ℝ) (y : Label) :=
  (I.g o v y)⁻¹ * Y (I.A o) M (point v y)

def target (A : Instability.Cut) (o : Sky) (y : Label) :=
  (A.g o y)⁻¹ * face (A.g o) (A.b o) y

theorem raised_limit (ha : I.classicallyVacuum) (h : Homogeneous (I.A (pole j)) M)
    (hi : I.incoming 3 p ε m) (hp : p + 2*I.κ < 1) (hm : m ≤ 1/72) (hy : y ∈ disk) :
    First below (still y) y (mixed I (pole j) M) (target I.trace (pole j)) :=
  ((metric_limit ha hi j y).inv (Latitude.Frame.positive (n := 2) ha hi hm _ _).det_pos.ne').mul
    (shape_limit ha h hi hp hy)

theorem expansion_limit (ha : I.classicallyVacuum) (h : Homogeneous (I.A (pole j)) M)
    (hi : I.incoming 3 p ε m) (hp : p + 2*I.κ < 1) (hm : m ≤ 1/72) (hy : y ∈ disk) :
    First below (still y) y (read (μ (I.A (pole j)) M))
      (θ (I.trace.g (pole j)) (I.trace.b (pole j))) := by
  have hc := Latitude.Slice.trace (n := 2) ha hi j
  refine (raised_limit ha h hi hp hm hy).tr.congr ?_ ?_
  · exact within.mono fun v hv => Eventually.of_forall fun z =>
      h.expansion_eq (h.mem (point_mem hv z))
  exact Eventually.of_forall fun z =>
    (face_trace (Latitude.Frame.positive (n := 2) ha hi hm _)
      (hc.1.differentiable (by norm_num) z) _).symm

theorem square_limit (ha : I.classicallyVacuum) (h : Homogeneous (I.A (pole j)) M)
    (hi : I.incoming 3 p ε m) (hp : p + 2*I.κ < 1) (hm : m ≤ 1/72) (hy : y ∈ disk) :
    Tendsto (fun v => ((mixed I (pole j) M v y)^2).trace) below
      (𝓝 (θ (I.trace.g (pole j)) (I.trace.b (pole j)) y ^ 2 / 2 +
        Latitude.strain (I.trace.g (pole j)) (I.trace.b (pole j)) y / 4)) := by
  have hc := Latitude.Slice.trace (n := 2) ha hi j
  have ht := raised_limit ha h hi hp hm hy
  rw [← face_square (Latitude.Frame.positive (n := 2) ha hi hm _)
    (hc.1.differentiable (by norm_num) y)]
  simp only [pow_two]
  exact (ht.mul ht).tr.val

end Incoming
end Vacuum.Exterior
