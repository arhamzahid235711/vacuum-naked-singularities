module

public import Vacuum.Geometry.RayDomination
public import Vacuum.Geometry.ShellAbsolute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Volume integrability of the transported input on an arbitrary compact
part of the optical chart. The count is n+1 derivatives on the
regularized scalar and n derivatives on its affine derivative.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory Set Filter Shell

def weightedSum (n : ℕ) (σ : ℝ) (f : Scalar) (x : Vec) :=
  mag σ x * sumSq n f x

def transportInput (n : ℕ) (σ A B : ℝ) (f : Scalar) (x : Vec) :=
  A * weightedSum n σ (normal f) x + B * sumSq n f x

structure RayDomain (n : ℕ) (S : Set Vec) (f : Scalar) : Prop where
  compact : IsCompact S
  patch_mem : S ⊆ patch
  annulus : ∀ x ∈ S, x 0 ≠ 0 → Annular x
  smooth : ∀ x ∈ S, ContDiffAt ℝ (↑(n+1:ℕ)) f x

variable {n : ℕ} {S : Set Vec} {f : Scalar} {A B σ : ℝ}

theorem weightedSum_nonneg (n : ℕ) (σ : ℝ) (f : Scalar) (x : Vec) :
    0 ≤ weightedSum n σ f x :=
  mul_nonneg (mag_nonneg ..) (sumSq_nonneg ..)

theorem transport_nonneg (n : ℕ) (σ : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (f : Scalar) (x : Vec) :
    0 ≤ transportInput n σ A B f x :=
  add_nonneg (mul_nonneg ha (weightedSum_nonneg ..)) (mul_nonneg hb (sumSq_nonneg ..))

theorem mag_measurable (σ : ℝ) : Measurable (mag σ) := by
  have h (i : Fin 4) : Measurable (fun x : Vec => x i) := measurable_pi_apply _
  exact (continuous_abs.measurable.comp ((h 0).div (h 1))).pow_const _

theorem compact_mag (hc : IsCompact S) (hk : S ⊆ patch) (hs : -1 < σ) :
    IntegrableOn (mag σ) S := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (continuous_id (X:=Vec)).continuousOn
  have hle : (fun _ : Fin 4 => -|B|) ≤ fun _ => |B| := fun _ => neg_le_self (abs_nonneg _)
  have ht : S ⊆ Icc (fun _ : Fin 4 => -|B|) (fun _ => |B|) := by
    intro x hx
    have he (i : Fin 4) : |x i| ≤ |B| :=
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_le_pi_norm x i).trans ((hB x hx).trans (le_abs_self _)))
    exact ⟨fun i => (abs_le.mp (he i)).1,fun i => (abs_le.mp (he i)).2⟩
  have hw : ContinuousOn (fun x : Vec => |x 1| ^ (-σ)) S :=
    (continuous_apply 1).abs.continuousOn.rpow_const
      fun _ hx => Or.inl (abs_pos.mpr (hk hx).2.ne').ne'
  apply (((abs_power_box hle hs).mono_set ht).mul_continuousOn hw hc).congr_fun _
    hc.measurableSet
  intro x _
  change |x 0|^σ * |x 1|^(-σ) = _
  rw [mag,abs_div,Real.div_rpow (abs_nonneg _) (abs_nonneg _),
    Real.rpow_neg (abs_nonneg _),div_eq_mul_inv]

theorem masked_measurable {F : Vec → ℝ} (hs : MeasurableSet S) (hf : ContinuousOn F S) :
    Measurable (S.indicator F) := by
  classical
  exact hf.measurable_piecewise continuousOn_const hs

namespace RayDomain

variable (h : RayDomain n S f)
include h

theorem sum_cont : ContinuousOn (sumSq n f) S := fun x hx =>
  (sumSq_cont ((h.smooth x hx).of_le (Nat.cast_le.mpr (Nat.le_succ n)))).continuousWithinAt

theorem source_cont : ContinuousOn (sumSq n (normal f)) S := fun x hx =>
  (sumSq_cont (normal_reg (h.smooth x hx) (n:=n) (by omega))).continuousWithinAt

theorem source_integrable (hs : -1 < σ) : IntegrableOn (weightedSum n σ (normal f)) S :=
  (compact_mag h.compact h.patch_mem hs).mul_continuousOn h.source_cont h.compact

theorem input_integrable (hs : -1 < σ) (A B : ℝ) :
    IntegrableOn (transportInput n σ A B f) S :=
  ((h.source_integrable hs).const_mul A).add
    ((h.sum_cont.integrableOn_compact h.compact).const_mul B)

theorem input_measurable (σ A B : ℝ) :
    Measurable (S.indicator (transportInput n σ A B f)) := by
  have hm := h.compact.measurableSet
  unfold transportInput weightedSum
  simp only [indicator_add,indicator_mul]
  exact ((measurable_const.indicator hm).mul
    (((mag_measurable _).indicator hm).mul (masked_measurable hm h.source_cont))).add
    ((measurable_const.indicator hm).mul (masked_measurable hm h.sum_cont))

theorem input_integral (hs : -1 < σ) (A B : ℝ) :
    (∫ x in S, transportInput n σ A B f x) =
      A * (∫ x in S, weightedSum n σ (normal f) x) + B * (∫ x in S, sumSq n f x) := by
  unfold transportInput
  rw [integral_add ((h.source_integrable hs).const_mul _)
    ((h.sum_cont.integrableOn_compact h.compact).const_mul _),
    integral_const_mul,integral_const_mul]

end RayDomain
end Vacuum.Geometry.Spin.Spherical.Calc
