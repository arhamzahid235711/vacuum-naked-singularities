module

public import Vacuum.Geometry.CrossTransport
public import Vacuum.Geometry.RayBand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
An initial graph in the incoming coordinate. The graph may move
in the angular variables. The trace used in the transport estimate
is the restriction of the commuted fields, with no extra derivative
of the initial graph. The fixed ratio graph is a special case.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set MeasureTheory Filter

structure InitialGraph (S : Set Vec) where
  labels : Set RayLabels
  time : RayLabels → ℝ
  compact : IsCompact labels
  continuous : ContinuousOn time labels
  face : ∀ w ∈ labels, separate.symm (time w,w) ∈ S
  projects : ∀ x ∈ S, (separate x).2 ∈ labels
  reaches : ∀ x ∈ S, let a := time (separate x).2
    a ≤ x 0 ∧ MapsTo (incomingLine x) (Icc a (x 0)) S

namespace InitialGraph

variable {S : Set Vec} (g : InitialGraph S) {F : Vec → ℝ} {A : ℝ}

def initial (w : RayLabels) := separate.symm (g.time w,w)

def mass (F : Vec → ℝ) := ∫ w in g.labels, F (g.initial w)

theorem continuousOn : ContinuousOn g.initial g.labels := by
  have he : g.initial = fun w => ![g.time w,w.1,w.2 0,w.2 1] :=
    funext fun w => separate_symm ..
  rw [he]
  apply continuousOn_pi.mpr
  intro i
  fin_cases i <;> simp
  · exact g.continuous
  all_goals fun_prop

theorem trace (hf : ContinuousOn F S) : ContinuousOn (F ∘ g.initial) g.labels :=
  hf.comp g.continuousOn g.face

theorem finite (hf : ContinuousOn F S) : IntegrableOn (F ∘ g.initial) g.labels :=
  (g.trace hf).integrableOn_compact g.compact

theorem anchor (hs : IsCompact S) (hf : ContinuousOn F S) (hn : ∀ x ∈ S, 0 ≤ F x)
    (ha : g.mass F ≤ A) : Anchored S F A := by
  classical
  let P := g.labels.indicator (F ∘ g.initial)
  have ht := g.compact.measurableSet
  have hm : Measurable P := (g.trace hf).measurable_piecewise continuousOn_const ht
  have hp : ∀ w, 0 ≤ P w := fun _ => indicator_nonneg (fun w hw => hn _ (g.face w hw)) _
  apply Anchored.graph g.time P hm hp ((g.finite hf).integrable_indicator ht)
    ((integral_indicator ht).trans_le ha)
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  exact ⟨(g.reaches x hx).1,(g.reaches x hx).2,(indicator_of_mem
    (g.projects x hx) (F ∘ g.initial)).symm.le⟩

end InitialGraph

namespace RatioBand

def firstGraph {a b : ℝ} (h : a ≤ b) : InitialGraph (strip a b) where
  labels := Icc (1:ℝ) 2 ×ˢ Round.disk
  time w := a*w.1
  compact := isCompact_Icc.prod isCompact_Icc
  continuous := by fun_prop
  face := by
    rintro ⟨v,θ⟩ ⟨hv,hθ⟩
    rw [separate_symm]
    exact tile hv (show a*v/v ∈ Icc a b by
      rw [mul_div_cancel_right₀ _ (zero_lt_one.trans_le hv.1).ne']
      exact left_mem_Icc.mpr h) θ hθ
  projects := by
    intro x hx
    rw [separate_apply]
    obtain ⟨hv,_,h₂,h₃⟩ := strip_iff.mp hx
    refine ⟨hv,?_⟩
    constructor <;> intro i <;> fin_cases i
    · exact h₂.1
    · exact h₃.1
    · exact h₂.2
    · exact h₃.2
  reaches := by
    intro x hx
    rw [separate_apply]
    obtain ⟨hv,hr,h₂,h₃⟩ := strip_iff.mp hx
    have hp := zero_lt_one.trans_le hv.1
    refine ⟨(le_div_iff₀ hp).mp hr.1,?_⟩
    intro t ht
    rw [incomingLine_point]
    exact strip_iff.mpr ⟨hv,⟨(le_div_iff₀ hp).mpr ht.1,
      (div_le_iff₀ hp).mpr (ht.2.trans ((div_le_iff₀ hp).mp hr.2))⟩,h₂,h₃⟩

end RatioBand
end Vacuum.Geometry.Spin.Spherical.Calc
