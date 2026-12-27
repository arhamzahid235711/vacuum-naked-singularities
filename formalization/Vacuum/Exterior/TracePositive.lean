module

public import Vacuum.Exterior.SkyOverlap

/-!
Nondegeneracy of the limiting cut in every physical frame
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

namespace Frame
open scoped Matrix
variable {o p : Sky} {x : Label} {I : InteriorInput}

theorem quadratic (A : Screen) (v : Label) : star v ⬝ᵥ A.mulVec v = form A v v := by
  simp [dotProduct,Matrix.mulVec,form,Fin.sum_univ_two]
  ring

theorem norm_form (A : Screen) (v u : Label) :
    |form A v u| ≤ 4 * ‖A‖ * ‖v‖ * ‖u‖ := by
  have h (i j : Fin 2) : ‖A i j * v i * u j‖ ≤ ‖A‖ * ‖v‖ * ‖u‖ := by
    rw [norm_mul,norm_mul]
    gcongr
    · exact Matrix.norm_apply_le_frobenius_norm _ _ _
    · exact norm_le_pi_norm v _
    · exact norm_le_pi_norm u _
  rw [← Real.norm_eq_abs,form]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)).trans ?_)
  simp
  linarith

theorem weight (hx : x ∈ disk) : 1/3 ≤ w x := by
  have hh : ‖x‖ ≤ 2 := by simpa [disk] using hx
  have h (i : Fin 2) : (x i)^2 ≤ 4 := by
    have hi := (norm_le_pi_norm x i).trans hh
    rw [Real.norm_eq_abs] at hi
    nlinarith [abs_nonneg (x i),sq_abs (x i)]
  unfold w r2
  rw [le_div_iff₀ (by positivity)]
  linarith [h 0,h 1]

theorem lower {A : Screen} (hx : x ∈ disk) (hA : ‖A - Instability.round x‖ ≤ 1/72)
    (v : Label) : r2 v / 18 ≤ form A v v := by
  have h := (abs_le.mp (norm_form (A-Instability.round x) v v)).1
  have he : form (A-Instability.round x) v v = form A v v - form (Instability.round x) v v := by
    simp [form,Fin.sum_univ_two]
    ring
  rw [he,Slice.round_form,← sq,← sq,← r2] at h
  have hb := sup_r2 v
  have hw : 1/9 ≤ w x ^ 2 := by nlinarith [weight hx]
  have hv : 0 ≤ r2 v := (sq_nonneg _).trans hb
  linarith [mul_le_mul_of_nonneg_right hw hv,
    mul_le_mul_of_nonneg_right hA (sq_nonneg ‖v‖)]


theorem symmetric (h : I.classicallyVacuum) (o : Sky) (x : Label) :
    (I.trace.g o x).IsHermitian := by
  obtain ⟨_,_,_,hg⟩ := h.2.1 o
  have hh := (h.2.2.2 o x).1
  have he : ∀ᶠ v in 𝓝[<] (0:ℝ), Sheet.transpose (I.g o v x) = I.g o v x := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)] with v hv
    exact Sheet.trans _ (hg (pair (-1) v x) hv).1.2
  rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
  exact tendsto_nhds_unique_of_eventuallyEq
    (Sheet.transpose.continuous.continuousAt.tendsto.comp hh) hh he

theorem positive {n : ℕ} {ε p m : ℝ} (h : I.classicallyVacuum) (hi : I.incoming (n+1) p ε m)
    (hm : m ≤ 1/72) (o : Sky) (x : Label) : (I.trace.g o x).PosDef := by
  obtain ⟨j,hj,hx⟩ := cover (skyChart o x)
  have ht := trace_pull h o (pole j) x _ (sky_unchart hj).symm
  have he := ((Slice.trace h hi j).2.1 _ hx).2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero,Pi.sub_apply] at he
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (symmetric h o x) ?_
  intro v hv
  rw [quadratic,ht.2.2]
  exact lt_of_lt_of_le (div_pos (radial_pos ((map_ne_zero_iff _ ht.1.1).mpr hv))
    (by norm_num)) (lower hx (he.trans hm) _)


theorem metric_formula {A : Instability.Cut} (ha : pull A A id)
    (hp : skyChart o x ∈ domain p) :
    A.g o x = Front.congruence (Front.jac (transition id o p) x)
      (A.g p (transition id o p x)) :=
  form_change ((smooth hp 1).differentiableAt one_ne_zero)
    (ha o p x _ (change hp).symm).2.2

theorem shift_formula {A : Instability.Cut} (ha : pull A A id)
    (hp : skyChart o x ∈ domain p) :
    A.b o x = fderiv ℝ (transition id p o) (transition id o p x)
      (A.b p (transition id o p x)) := by
  rw [← (ha o p x _ (change hp).symm).2.1]
  exact (cancel hp _).symm

theorem regular_at {A : Instability.Cut} (ha : pull A A id)
    (hp : skyChart o x ∈ domain p) {n : ℕ}
    (hg : ContDiff ℝ n (A.g p)) (hb : ContDiff ℝ n (A.b p)) :
    ContDiffAt ℝ n (A.g o) x ∧ ContDiffAt ℝ n (A.b o) x := by
  have hφ := smooth hp (↑n)
  constructor
  · have ht := Change.jac_smooth (n := n) (smooth hp _)
    have hm := hg.contDiffAt.comp x hφ
    have hs := Sheet.transpose.contDiff.contDiffAt.comp x ht
    refine ((ht.mul hm).mul hs).congr_of_eventuallyEq ?_
    filter_upwards [near hp] with y hy
    exact metric_formula ha hy
  · have ht := ((smooth (there hp) (↑n+1)).fderiv_right le_rfl).comp x hφ
    refine (ht.clm_apply (hb.contDiffAt.comp x hφ)).congr_of_eventuallyEq ?_
    filter_upwards [near hp] with y hy
    exact shift_formula ha hy

/-- The induced trace is itself a valid cut with no separate
regularity hypothesis on the limit or on its axial representative. -/
theorem valid {n : ℕ} {ε p m : ℝ} (h : I.classicallyVacuum) (hi : I.incoming (n+1) p ε m)
    (hm : m ≤ 1/72) : I.trace.valid n := by
  refine ⟨trace_pull h,fun o x => ⟨positive h hi hm o x,?_⟩⟩
  obtain ⟨j,hj,_⟩ := cover (skyChart o x)
  have ht := Slice.trace h hi j
  exact regular_at (trace_pull h) hj ht.1 ht.2.2.1

theorem supplied_cut {O : Orders} {J : Options O} {i : Prescription}
    {F : Sky ≃ₜ Sky} {C εSR : ℝ} (h : J.supplied i I F C εSR)
    (hm : C*(J.S.d*εSR) ≤ 1/72) : I.trace.valid J.K := by
  obtain ⟨_,_,hi⟩ := h.1
  exact valid hi.1 (hi.2.2.2 _ (Slice.levels J).2).1 hm

end Frame
end Latitude
end Vacuum.Exterior
