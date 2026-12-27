module

public import Vacuum.Exterior.FrozenSolution
public import Vacuum.Exterior.LongTime

/-!
Angular decay for the tensor propagator on a compact chart
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Front
open Vacuum.Exterior.Angular Forward

/-- Cayley--Hamilton for the metric. The remainder controls the
ordinary operator norm, including tensors without trace constraints. -/
theorem slot_identity {g : Screen} (hg : g.PosDef) (V : Screen) :
    (V*g*V.transpose).trace * g.trace = g.det * ‖V‖^2 + ‖V*g‖^2 := by
  have he : g 1 0 = g 0 1 := congrArg (fun m : Screen => m 0 1) (Sheet.trans _ hg)
  simp only [Optical.frobenius_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.transpose_apply,Matrix.det_fin_two,he]
  ring

theorem slot_bound {g G V : Screen} {r : ℝ} (hg : g.PosDef)
    (he : V * g * V.transpose = r • G) :
    ‖V‖^2 ≤ G.trace * (g.trace / g.det) * r := by
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hg.det_pos]
  have ha := slot_identity hg V
  rw [he,Matrix.trace_smul,smul_eq_mul] at ha
  nlinarith [sq_nonneg ‖V*g‖]

variable {A : Front} {κ : ℝ} (S : A.Push κ) {K : Set Label} {d : ℝ}

theorem propagator_decay (R : A.Regular κ) (hK : IsCompact K)
    (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K)
    (hd : ∀ z, A.σ κ z ≤ -d) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → ∀ x ∈ K, ‖S.P t x‖ ≤ C * Real.exp (-d*t) := by
  have hc := R.metric.continuous
  have hd' : Continuous (fun z => (A.g z).trace / (A.g z).det) :=
    hc.matrix_trace.div hc.matrix_det (fun z => (R.positive z).det_pos.ne')
  obtain ⟨C,hC⟩ := (hK.prod hK).exists_bound_of_continuousOn
    ((hc.matrix_trace.comp continuous_fst).mul (hd'.comp continuous_snd)).continuousOn
  refine ⟨|C|,fun t ht x hx => ?_⟩
  obtain ⟨V,hV,h⟩ := metric_frame S R ht x
  have hv : ‖V‖^2 ≤ |C| * Real.exp (-d*t) := by
    apply (slot_bound (R.positive _) h).trans
    refine mul_le_mul ?_ (weight_bound S R.rate hd x ht) (Real.exp_pos _).le (abs_nonneg _)
    exact (le_abs_self _).trans ((hC (x,S.x t x) ⟨hx,hφ _ ht hx⟩).trans (le_abs_self _))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro H
  rw [hV]
  refine (norm_mul_le _ _).trans ?_
  rw [Matrix.frobenius_norm_transpose]
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg V)).trans ?_
  rw [mul_right_comm,← sq]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)


variable {n : ℕ} {ε β B : ℝ}

/-- The loss δ = n β in the exponent is absorbed before the
amplitude is fixed. The constant may diverge as ε goes to zero. -/
theorem angular_decay (R : A.Regular κ) (hK : IsCompact K)
    (hb : ContDiff ℝ (n+1:ℕ) A.b) (hL : ContDiff ℝ (n+1:ℕ) (A.spin κ))
    (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K)
    (hε : 0 < ε) (hβ : 0 ≤ β) (hm : n * β < 1/100)
    (hd : ∀ z, A.σ κ z ≤ -(ε^2/5))
    (hj : ∀ t, 0 ≤ t → ∀ x ∈ K, ‖fderiv ℝ (S.x t) x‖ ≤ B*Real.exp (β*ε^2*t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Two, ContDiff ℝ n f →
      ∀ m, 0 ≤ m → Travel.size n f K m → ∀ j ≤ n, ∀ t, 0 ≤ t → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (S.apply f t) x‖ ≤ C*m * Real.exp (-(ε^2/8)*t) := by
  obtain ⟨_,hP⟩ := propagator_decay S R hK hφ hd
  have hh : ε^2/8 + n*(β*ε^2) < ε^2/5 := by
    linarith [sq_pos_of_pos hε, mul_lt_mul_of_pos_right hm (by positivity : 0 < ε^2)]
  exact S.exponential hb (A.regular_operator hL) hK hφ (by positivity) hh hP hj

theorem compact_size {f : Two} (hf : ContDiff ℝ n f) (hK : IsCompact K) :
    ∃ m : ℝ, 0 ≤ m ∧ Travel.size n f K m := by
  obtain ⟨m,hm,h⟩ := bounded_interval (T := 0) (F := fun _ => f) (hf.comp contDiff_snd) hK
  exact ⟨m,zero_le_one.trans hm,fun j hj => h j hj 0 ⟨le_rfl,le_rfl⟩⟩

theorem terminal_jets (R : A.Regular κ) (hK : IsCompact K)
    (hb : ContDiff ℝ (n+1:ℕ) A.b) (hL : ContDiff ℝ (n+1:ℕ) (A.spin κ))
    (hφ : ∀ t, 0 ≤ t → MapsTo (S.x t) K K)
    (hε : 0 < ε) (hβ : 0 ≤ β) (hm : n * β < 1/100)
    (hd : ∀ z, A.σ κ z ≤ -(ε^2/5))
    (hj : ∀ t, 0 ≤ t → ∀ x ∈ K, ‖fderiv ℝ (S.x t) x‖ ≤ B*Real.exp (β*ε^2*t))
    (hh : ContDiff ℝ n A.h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a v, v ∈ Ioc 0 a → ∀ j ≤ n, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (terminal S a v - A.h) x‖ ≤ C * ((v/a) ^ (ε^2/8)) := by
  obtain ⟨C,hC,h⟩ := angular_decay S R hK hb hL hφ hε hβ hm hd hj
  obtain ⟨m,h₀,h₁⟩ := compact_size hh hK
  refine ⟨C*m,by positivity, fun a v hv j h' x hx => ?_⟩
  have he : terminal S a v - A.h = -(S.apply A.h (elapsed a v)) := by
    ext1 z
    simp [terminal,shearTime]
  have ha := hv.1.trans_le hv.2
  rw [he,iteratedFDeriv_neg_apply,norm_neg,Real.rpow_def_of_pos (div_pos hv.1 ha),
    Real.log_div hv.1.ne' ha.ne',
    show (Real.log v - Real.log a) * (ε^2/8) = -(ε^2/8) * elapsed a v by unfold elapsed; ring]
  exact h _ hh _ h₀ h₁ j h' _ (nonnegative_time hv) x hx

end Front
end Vacuum.Exterior
