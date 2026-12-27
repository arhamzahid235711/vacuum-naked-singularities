module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Order.ProjIcc

/-!
# Affine initial values on the outgoing sheet

The relevant small parameter is an integral of the coefficient norm.
Taking the supremum first would discard the weak power bound near
the rough interface. Keep the operator on the entire closed interval
to differentiate the solution in the angular parameters.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior

namespace ODE
variable {Y : ℝ} {E : Type*} [NormedAddCommGroup E]

abbrev Path (Y : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0:ℝ) Y, E)
abbrev Coeff (Y : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Path Y (E →L[ℝ] E)

variable (h : 0 ≤ Y)

def lift (f : Path Y E) (t : ℝ) : E := f (projIcc 0 Y h t)

theorem lift_cont (f : Path Y E) : Continuous (lift h f) :=
  f.continuous.comp continuous_projIcc

@[simp] theorem lift_val (f : Path Y E) (t : Icc (0:ℝ) Y) : lift h f t = f t := by
  simp [lift]

variable [NormedSpace ℝ E]

def primitive (f : Path Y E) (x : ℝ) : E :=
  ∫ t in (0:ℝ)..x, lift h f t

variable [CompleteSpace E]

theorem primitive_deriv (f : Path Y E) (x : ℝ) :
    HasDerivAt (primitive h f) (lift h f x) x := by
  have hc := lift_cont h f
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

def prim (f : Path Y E) : Path Y E :=
  ⟨fun x => primitive h f x, (continuous_iff_continuousAt.mpr
    (fun x => (primitive_deriv h f x).continuousAt)).comp continuous_subtypeVal⟩

def act (A : Coeff Y E) (f : Path Y E) : Path Y E :=
  ⟨fun x => A x (f x), A.continuous.clm_apply f.continuous⟩

def mass (A : Coeff Y E) : ℝ := ∫ t in (0:ℝ)..Y, ‖lift h A t‖

omit [CompleteSpace E] in
theorem mass_nonneg (A : Coeff Y E) : 0 ≤ mass h A :=
  intervalIntegral.integral_nonneg h fun _ _ => norm_nonneg _


omit [CompleteSpace E] in
theorem mass_le (A : Coeff Y E) : mass h A ≤ Y * ‖A‖ := by
  have hp : Continuous (fun t => ‖lift h A t‖) := (lift_cont h A).norm
  calc
    _ ≤ ∫ _ in (0:ℝ)..Y, ‖A‖ :=
      intervalIntegral.integral_mono_on h (hp.intervalIntegrable _ _)
        intervalIntegrable_const (fun _ _ => A.norm_coe_le_norm _)
    _ = Y * ‖A‖ := by simp

theorem bound (A : Coeff Y E) (f : Path Y E) :
    ‖prim h (act A f)‖ ≤ mass h A * ‖f‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (mass_nonneg h A) (norm_nonneg _))]
  intro x
  have hc := (lift_cont h A).norm
  have ha := (lift_cont h (act A f)).norm
  calc
    _ ≤ ∫ t in (0:ℝ)..(x:ℝ), ‖lift h (act A f) t‖ :=
      intervalIntegral.norm_integral_le_integral_norm x.2.1
    _ ≤ ∫ t in (0:ℝ)..(x:ℝ), ‖lift h A t‖ * ‖f‖ := by
      refine intervalIntegral.integral_mono_on x.2.1 (ha.intervalIntegrable _ _)
        ((hc.mul continuous_const).intervalIntegrable _ _) ?_
      intro t _
      exact ((lift h A t).le_opNorm (lift h f t)).trans
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))
    _ ≤ _ := by
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right
        (intervalIntegral.integral_mono_interval le_rfl x.2.1 x.2.2
          (Eventually.of_forall fun _ => norm_nonneg _) (hc.intervalIntegrable _ _))
        (norm_nonneg _)

def bilinear : Coeff Y E →ₗ[ℝ] Path Y E →ₗ[ℝ] Path Y E where
  toFun A :=
    { toFun := fun f => prim h (act A f)
      map_add' := by
        intro f g
        ext x
        exact (show (∫ t in (0:ℝ)..(x:ℝ), lift h (act A (f + g)) t) =
          _ + _ by
            simp only [lift,act,ContinuousMap.coe_mk,add_apply,map_add]
            exact intervalIntegral.integral_add ((lift_cont h (act A f)).intervalIntegrable _ _)
              ((lift_cont h (act A g)).intervalIntegrable _ _))
      map_smul' := by
        intro c f
        ext x
        simp [prim,primitive,lift,act,intervalIntegral.integral_smul] }
  map_add' := by
    intro A B
    ext f x
    change (∫ t in (0:ℝ)..(x:ℝ), lift h (act (A+B) f) t) = _ + _
    simp only [lift,act,ContinuousMap.coe_mk,add_apply]
    exact intervalIntegral.integral_add ((lift_cont h (act A f)).intervalIntegrable _ _)
      ((lift_cont h (act B f)).intervalIntegrable _ _)
  map_smul' := by
    intro c A
    ext f x
    simp [prim,primitive,lift,act,intervalIntegral.integral_smul]

def op : Coeff Y E →L[ℝ] Path Y E →L[ℝ] Path Y E :=
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (E := Coeff Y E)
    (F := Path Y E) (G := Path Y E) (bilinear h) Y (fun A f => (bound h A f).trans
    (mul_le_mul_of_nonneg_right (mass_le h A) (norm_nonneg _)))


theorem op_le (A : Coeff Y E) : ‖op h A‖ ≤ mass h A :=
  ContinuousLinearMap.opNorm_le_bound _ (mass_nonneg h A) (bound h A)

theorem unit {A : Coeff Y E} (hm : mass h A < 1) : IsUnit (1 - op h A) :=
  (Units.oneSub (op h A) ((op_le h A).trans_lt hm)).isUnit

def solution (A : Coeff Y E) (e : E) : Path Y E :=
  Ring.inverse (1 - op h A) (ContinuousMap.const _ e)

theorem equation {A : Coeff Y E} (hm : mass h A < 1) (e : E) :
    solution h A e = ContinuousMap.const _ e + prim h (act A (solution h A e)) := by
  have he := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (unit h hm))
    (ContinuousMap.const _ e)
  exact sub_eq_iff_eq_add.mp (show solution h A e - op h A (solution h A e) =
    ContinuousMap.const _ e from he)

theorem unique {A : Coeff Y E} (hm : mass h A < 1) (e : E) (u : Path Y E)
    (hu : u = ContinuousMap.const _ e + prim h (act A u)) :
    u = solution h A e := by
  have hid := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (unit h hm)) u
  have left : (1 - op h A) u = ContinuousMap.const _ e :=
    sub_eq_iff_eq_add.mpr hu
  exact (show Ring.inverse (1 - op h A) ((1 - op h A) u) = u from hid).symm.trans
    (congrArg (fun f => Ring.inverse (1 - op h A) f) left)

theorem solution_initial {A : Coeff Y E} (hm : mass h A < 1) (e : E) :
    solution h A e ⟨0,le_rfl,h⟩ = e := by
  rw [equation h hm e]
  simp [prim,primitive]

theorem solution_deriv {A : Coeff Y E} (hm : mass h A < 1) (e : E)
    {x : ℝ} (hx : x ∈ Icc 0 Y) :
    HasDerivWithinAt (lift h (solution h A e)) (A ⟨x,hx⟩ (solution h A e ⟨x,hx⟩))
      (Icc 0 Y) x := by
  let f := act A (solution h A e)
  have hder := (primitive_deriv h f x).const_add e
  have he : lift h f x = A ⟨x,hx⟩ (solution h A e ⟨x,hx⟩) := lift_val h f ⟨x,hx⟩
  rw [he] at hder
  have eq : EqOn (lift h (solution h A e)) (fun y => e + primitive h f y) (Icc 0 Y) := by
    intro y hy
    rw [lift_val h _ (⟨y,hy⟩ : Icc (0:ℝ) Y)]
    exact DFunLike.congr_fun (equation h hm e) ⟨y,hy⟩
  exact hder.hasDerivWithinAt.congr eq (eq hx)


theorem norm_solution {A : Coeff Y E} (hm : mass h A < 1) (e : E) :
    ‖solution h A e‖ ≤ ‖e‖ / (1 - mass h A) := by
  have h₁ : ‖ContinuousMap.const (Icc (0:ℝ) Y) e‖ ≤ ‖e‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
  have h₂ := (congrArg norm (equation h hm e)).le.trans
    ((norm_add_le _ _).trans (add_le_add h₁ (bound h A (solution h A e))))
  apply (le_div_iff₀ (sub_pos.mpr hm)).mpr
  rw [mul_sub,mul_one,mul_comm _ (mass h A)]
  exact sub_le_iff_le_add.mpr h₂

theorem deviation {A : Coeff Y E} (hm : mass h A < 1) (e : E)
    (x : Icc (0:ℝ) Y) :
    ‖solution h A e x - e‖ ≤ mass h A * (‖e‖ / (1 - mass h A)) := by
  have h₁ := DFunLike.congr_fun (equation h hm e) x
  rw [h₁,add_apply,ContinuousMap.const_apply,add_sub_cancel_left]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans ((bound h A _).trans
    (mul_le_mul_of_nonneg_left (norm_solution h hm e) (mass_nonneg h A)))

def constants (Y : ℝ) : E →L[ℝ] Path Y E :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const _ x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (by
    intro x
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem smooth {A : Z → Coeff Y E} {e : Z → E} {n : WithTop ℕ∞} {z : Z}
    (ha : ContDiffAt ℝ n A z) (he : ContDiffAt ℝ n e z) (hm : mass h (A z) < 1) :
    ContDiffAt ℝ n (fun w => solution h (A w) (e w)) z := by
  let L : Coeff Y E →L[ℝ] (Path Y E →L[ℝ] Path Y E) := op h
  have hop := ContinuousLinearMap.contDiff (n := n) (𝕜 := ℝ)
    (E := Coeff Y E) (F := Path Y E →L[ℝ] Path Y E) L
  have hc := ContinuousLinearMap.contDiff (n := n) (𝕜 := ℝ)
    (E := E) (F := Path Y E) (constants Y)
  have hl : ContDiffAt ℝ n (fun w => 1 - L (A w)) z :=
    contDiffAt_const.sub (hop.contDiffAt.comp z ha)
  have hu : IsUnit (1 - L (A z)) := unit h hm
  have hi := contDiffAt_ringInverse ℝ (n := n) (R := Path Y E →L[ℝ] Path Y E) hu.unit
  have hh : ContDiffAt ℝ n Ring.inverse (1 - L (A z)) := hi
  exact (hh.comp z hl).clm_apply (hc.contDiffAt.comp z he)

theorem increment {x : ℝ} (hx : x ∈ Icc 0 Y)
    {f g : ℝ → E} (hf : ∀ t ∈ Icc (0:ℝ) Y, HasDerivWithinAt f (g t) (Icc 0 Y) t)
    (hg : ContinuousOn g (Icc 0 Y)) : (∫ t in (0:ℝ)..x, g t) = f x - f 0 := by
  have sub : Icc (0:ℝ) x ⊆ Icc 0 Y := Icc_subset_Icc le_rfl hx.2
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
    ((show ContinuousOn f (Icc 0 Y) from fun t ht => (hf t ht).continuousWithinAt).mono sub)
    ?_ (ContinuousOn.intervalIntegrable_of_Icc hx.1 (hg.mono sub))
  intro t ht
  exact ((hf t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
    (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))).hasDerivWithinAt

theorem eq_solution {A : Coeff Y E} (hm : mass h A < 1)
    {f : ℝ → E} (hf : ∀ t ∈ Icc (0:ℝ) Y, HasDerivWithinAt f
      (lift h A t (f t)) (Icc 0 Y) t) {x : ℝ} (hx : x ∈ Icc 0 Y) :
    f x = solution h A (f 0) ⟨x,hx⟩ := by
  have hc : ContinuousOn f (Icc 0 Y) := fun t ht => (hf t ht).continuousWithinAt
  let u : Path Y E := ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
  suffices hu : u = solution h A (f 0) by
    exact DFunLike.congr_fun hu ⟨x,hx⟩
  apply unique h hm
  ext t
  change f t = f 0 + ∫ y in (0:ℝ)..(t:ℝ), lift h (act A u) y
  have he : ∀ y ∈ Icc (0:ℝ) Y, HasDerivWithinAt f (lift h (act A u) y) (Icc 0 Y) y := by
    intro y hy
    rw [lift_val h _ (⟨y,hy⟩ : Icc (0:ℝ) Y)]
    have d := hf y hy
    rw [lift_val h _ (⟨y,hy⟩ : Icc (0:ℝ) Y)] at d
    exact d
  rw [increment t.2 he (lift_cont h _).continuousOn,add_sub_cancel]

end ODE
end Vacuum.Exterior
