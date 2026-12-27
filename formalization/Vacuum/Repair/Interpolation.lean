module

public import Vacuum.Repair.UniformJets

/-!
# A differentiable series with bounded higher derivatives and geometric decay
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {f : Scalar} {t C M q : ℝ} {F : Family}

theorem slope_axis (hf : Differentiable ℝ f) (ht : 0 < t) (i : Index) (x : Space) :
    ∃ c ∈ Ioo 0 t, diff i f (x+c • axis i) = (f (x+t • axis i) - f x)/t := by
  let g (u : ℝ) := x+u • axis i
  have hd (u : ℝ) : HasDerivAt g (axis i) u := by
    simpa [g] using (((hasDerivAt_id' u).smul_const (axis i)).const_add x)
  have hh := exists_hasDerivAt_eq_slope (f ∘ g) (diff i f ∘ g) ht
    (hf.continuous.comp (continuous_iff_continuousAt.mpr
      (fun u => (hd u).continuousAt))).continuousOn
    (fun u _ => (hf (g u)).hasFDerivAt.comp_hasDerivAt u (hd u))
  simpa [Function.comp_def,g] using hh

theorem axis_interpolation (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (i : Index)
    (h₀ : ∀ x, |f x| ≤ C) (h₂ : ∀ x, |diff i (diff i f) x| ≤ M) (x : Space) :
    |diff i f x| ≤ M*t + (C+C)/t := by
  obtain ⟨c,hc,hc'⟩ := slope_axis (hf.differentiable (by simp)) ht i x
  obtain ⟨u,_,hu⟩ := slope_axis ((diff_smooth hf i).differentiable (by simp)) hc.1 i x
  have hM := (abs_nonneg _).trans (h₂ x)
  calc
    _ ≤ |diff i f (x+c • axis i) - diff i f x| + |diff i f (x+c • axis i)| := by
      simpa using abs_sub (diff i f (x+c • axis i))
        (diff i f (x+c • axis i) - diff i f x) |>.trans (add_comm _ _).le
    _ ≤ M*t + (C+C)/t := by
      apply add_le_add
      · rw [← (eq_div_iff hc.1.ne').mp hu, abs_mul, abs_of_pos hc.1]
        exact mul_le_mul (h₂ _) hc.2.le hc.1.le hM
      rw [hc', abs_div, abs_of_pos ht]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (h₀ _) (h₀ _))) ht.le

def GeometricDecay (F : Family) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ C : ℝ, ∀ n x, |F n x| ≤ C*q^n

def BoundedJets (F : Family) : Prop :=
  ∀ w : Word, ∃ C : ℝ, ∀ n x, |jet w (F n) x| ≤ C

lemma GeometricDecay.derivative (h : GeometricDecay F) (hs : SmoothFamily F)
    (i : Index) (h₂ : ∃ M, ∀ n x, |diff i (diff i (F n)) x| ≤ M) :
    GeometricDecay (prolong [i] F) := by
  obtain ⟨q,hq,hq',C,hC⟩ := h
  obtain ⟨M,hM⟩ := h₂
  have hp : 0 < Real.sqrt q := by positivity
  have he := Real.sq_sqrt hq.le
  refine ⟨Real.sqrt q,hp, by nlinarith, M + (C+C), fun n x => ?_⟩
  have ht : 0 < Real.sqrt q ^ n := by positivity
  apply (axis_interpolation (hs n) ht i (hC n) (hM n) x).trans
  have hh : q^n = (Real.sqrt q ^ n)^2 := by rw [← pow_mul, mul_comm n, pow_mul, he]
  rw [hh]
  apply le_of_eq
  field_simp

lemma GeometricDecay.all (h : GeometricDecay F) (hs : SmoothFamily F)
    (hb : BoundedJets F) (w : Word) : GeometricDecay (prolong w F) := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    exact ih.derivative (hs.prolonged w) i (hb (i::i::w))

theorem GeometricDecay.smooth_total (h : GeometricDecay F) (hs : SmoothFamily F)
    (hb : BoundedJets F) : ContDiff ℝ ∞ (JetSeries.total F []) := by
  apply contDiff_infty.mpr
  intro m
  apply JetSeries.contDiff
  refine ⟨fun n => contDiff_infty.mp (hs n) m, ?_⟩
  intro w _
  obtain ⟨q,hq,hq',C,hC⟩ := h.all hs hb w
  exact ⟨_, (summable_geometric_of_lt_one hq.le hq').mul_left C, hC⟩

end Vacuum.Repair
