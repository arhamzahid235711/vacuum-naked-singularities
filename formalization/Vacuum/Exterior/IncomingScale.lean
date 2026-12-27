module

public import Vacuum.Exterior.ScreenLie

/-!
Homothety on the original open double-null chart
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

variable {M : Lorentz} {A : NullFields} {x : Vec} {r : ℝ}

def stretch (r : ℝ) : Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![r*x 0,r*x 1,x 2,x 3]
      map_add' := fun x y => by ext i;fin_cases i <;> simp [mul_add]
      map_smul' := fun a x => by ext i;fin_cases i <;> simp [mul_left_comm] }

theorem stretch_pair (r u v : ℝ) (y : Label) :
    stretch r (pair u v y) = pair (r*u) (r*v) y := rfl

theorem stretch_J (r : ℝ) (i : Fin 2) : stretch r (J i) = J i := by
  change pair (r*0) (r*0) (Angular.e i) = pair 0 0 _
  simp

theorem at_point (x : Vec) : pair (x 0) (x 1) (ang x) = x := by
  ext i;fin_cases i <;> rfl

theorem stretch_one (x : Vec) : stretch 1 x = x := by
  conv_lhs => rw [← at_point x]
  rw [stretch_pair,one_mul,one_mul,at_point]

theorem open_negative : IsOpen negative :=
  (isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter
    (isOpen_lt (continuous_apply 1) continuous_const)

theorem stretched (hx : x ∈ negative) (hr : 0 < r) : stretch r x ∈ negative :=
  ⟨mul_lt_mul_of_pos_left hx.1 hr,mul_neg_of_pos_of_neg hr hx.2⟩

structure Homogeneous (A : NullFields) (M : Lorentz) : Prop extends Chart A M where
  domain : M.domain = negative
  dilation : ∀ x ∈ negative, ∀ r : ℝ, 0 < r →
    A.m (stretch r x) = A.m x ∧ A.g (stretch r x) = r^2 • A.g x ∧
      r • A.b (stretch r x) = A.b x

theorem realize {I : InteriorInput} (hi : I.classicallyVacuum) (o : Sky) :
    ∃ M, Homogeneous (I.A o) M := by
  obtain ⟨M,hd,hv,he⟩ := hi.2.1 o
  refine ⟨M,⟨⟨hv,hd.symm ▸ he⟩,hd,?_⟩⟩
  intro x hx r hr
  have ht := hi.1 _ _ hx.1 hx.2 r hr o (ang x)
  simp only [lapseSq,values,← stretch_pair,at_point] at ht
  exact ht

namespace Homogeneous
variable (h : Homogeneous A M)
include h

theorem mem (hx : x ∈ negative) : x ∈ M.domain := h.domain.symm ▸ hx

theorem mu_diff (hx : x ∈ negative) : DifferentiableAt ℝ (μ A M) x :=
  ((h.lapse_regular (h.mem hx)).differentiableAt (by norm_num)).mul
    (operatorTrace_diff (shape_diff (h.mem hx)))

theorem stretch_N (hx : x ∈ negative) (hr : 0 < r) :
    stretch r (N A x) = r • N A (stretch r x) := by
  have he := (h.dilation x hx r hr).2.2
  ext i
  rw [N,stretch_pair,N]
  fin_cases i <;> simp [pair,← he]

omit h in
theorem D_stretch (v : Vec) : D v (stretch r) x = stretch r v := by
  rw [D,(stretch r).hasFDerivAt.fderiv]

theorem metric_D (hx : x ∈ negative) (hr : 0 < r) (v : Vec) :
    D (stretch r v) A.g (stretch r x) = r^2 • D v A.g x := by
  have he : A.g ∘ stretch r =ᶠ[𝓝 x] fun y => r^2 • A.g y :=
    (open_negative.eventually_mem hx).mono fun _ hy => (h.dilation _ hy _ hr).2.1
  have hd := (h.metric_regular (h.mem (stretched hx hr))).differentiableAt (by norm_num)
  have hd' := (h.metric_regular (h.mem hx)).differentiableAt (by norm_num)
  have ht := D_congr he v
  rw [D_comp v hd (stretch r).differentiableAt,D_stretch,
    D_smul v (differentiableAt_const _) hd',D_const,zero_smul,add_zero] at ht
  exact ht

theorem combined_D (hx : x ∈ negative) (hr : 0 < r) :
    D (N A (stretch r x)) A.g (stretch r x) = r • D (N A x) A.g x := by
  have he := h.metric_D hx hr (N A x)
  rw [h.stretch_N hx hr,D,map_smul,pow_two,← smul_smul] at he
  exact smul_right_injective Screen hr.ne' he

theorem jac_D (hx : x ∈ negative) (hr : 0 < r) :
    r • jac A (stretch r x) = jac A x := by
  have he : (fun y => r • (A.b ∘ stretch r) y) =ᶠ[𝓝 x] A.b :=
    (open_negative.eventually_mem hx).mono fun _ hy => (h.dilation _ hy _ hr).2.2
  have hd := (h.shift_regular (h.mem (stretched hx hr))).differentiableAt (by norm_num)
  ext i j
  have ht := D_congr he (J i)
  rw [D_smul (J i) (differentiableAt_const _) (hd.comp _ (stretch r).differentiableAt),
    D_const,zero_smul,add_zero,D_comp _ hd (stretch r).differentiableAt,
    D_stretch,stretch_J] at ht
  exact congrFun ht j

theorem scaled_Y (hx : x ∈ negative) (hr : 0 < r) :
    Y A M (stretch r x) = r • Y A M x := by
  apply smul_right_injective Screen (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [smul_comm (2:ℝ) r,h.deformation (h.mem (stretched hx hr)),h.deformation (h.mem hx),
    h.combined_D hx hr,(h.dilation _ hx _ hr).2.1,← h.jac_D hx hr]
  simp only [Matrix.mul_smul,Matrix.smul_mul,pow_two,Matrix.transpose_smul,← smul_smul,smul_add]

theorem scaled_μ (hx : x ∈ negative) (hr : 0 < r) :
    r * μ A M (stretch r x) = μ A M x := by
  have hp := h.positive (h.mem hx)
  have hn := sq_pos_of_pos hr
  have := invertibleOfNonzero hn.ne'
  rw [h.expansion_eq (h.mem (stretched hx hr)),h.expansion_eq (h.mem hx),
    (h.dilation _ hx _ hr).2.1,h.scaled_Y hx hr,Matrix.inv_smul _ _ (IsUnit.mk0 _ hp.det_pos.ne'),
    invOf_eq_inv,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
    smul_eq_mul,smul_eq_mul]
  field_simp

end Homogeneous
end Incoming
end Vacuum.Exterior
