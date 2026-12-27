module

public import Vacuum.Cap.NormalProducts

/-! The horizontal directions of the normalized drift multiply
unweighted angular derivatives of the *difference*, and only small
angular derivatives of the second geometry. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

theorem SmallFields.reserve {M : Lorentz} {E : Tetrad} {x : Vec} {n : ℕ} {ε : ℝ}
    (h : SmallFields M E n x ε) : Reserve M E 1 x :=
  (show Reserve M E n x from ⟨h.chart.toFrameTwo,h.chart.inside,h.chart.metric,
    h.chart.tetrad⟩).weaken h.order

theorem horizontal_gap {i : Slot} {f g : Scalar} {x : Vec} (hi : Horizontal i)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normSq (du i f x - du i g x) ≤ angular (f-g) x := by
  have hh : du i f x - du i g x = D (axis i) (f-g) x := by
    have he : conormal i x = axis i := by rcases hi with rfl|rfl <;> simp [conormal]
    rw [du,du,he,← D_sub _ hf hg]
    rfl
  rw [hh]
  rcases hi with rfl|rfl
  · exact le_add_of_nonneg_right (normSq_nonneg _)
  · exact le_add_of_nonneg_left (normSq_nonneg _)

namespace Face

structure Contrast (P : Face) (x : Vec) (ε : ℝ) (f g : Scalar) : Prop where
  second : ShapeJet g x ε
  vertical : normSq (du 0 f x - du 0 g x) ≤ 1280*(P.curvature x + P.weighted x)
  angles : ∀ j, Horizontal j → normSq (du j f x - du j g x) ≤ P.gradients x

variable {P : Face} {x : Vec} {n : ℕ} {ε : ℝ} {a : Slot}

theorem Sample.angle_gaps (h : P.Sample n x ε) (ha : Normal a) :
    angular (P.system a).shear x ≤ P.gradients x ∧
    angular (P.system a).scalar x ≤ P.gradients x := by
  have ha₀ := angular_nonneg P.incoming x
  have ha₁ := angular_nonneg P.traceN x
  have ha₂ := angular_nonneg P.outgoing x
  have ha₃ := angular_nonneg P.traceL x
  unfold gradients
  rcases ha with rfl|rfl
  · rw [incoming_trace h.left.chart.optical h.right.chart.optical]
    change angular P.incoming x ≤ _ ∧ _
    constructor <;> linarith only [ha₀,ha₁,ha₂,ha₃]
  · obtain ⟨ht,hs⟩ := outgoing_identification h.left.reserve h.right.reserve
    have hw : square (P.system 1).shear x = square P.outgoing x := by
      simp only [square,system,physical,System.difference,shearL_eq,Pi.sub_apply,outgoing,
        ← map_sub,normSq_conj]
    unfold full at hs
    rw [hw] at hs
    rw [ht,add_right_cancel hs]
    constructor <;> linarith only [ha₀,ha₁,ha₂,ha₃]

theorem Sample.shear_contrast (h : P.Sample n x ε) (ha : Normal a) :
    P.Contrast x ε (shapeShear P.M P.E a) (shapeShear P.N P.F a) :=
  ⟨(h.right.shear ha).1,h.vertical_shear ha,fun _ hi =>
    (horizontal_gap hi (h.left.shear ha).1.regular (h.right.shear ha).1.regular).trans
      (h.angle_gaps ha).1⟩

theorem Sample.trace_contrast (h : P.Sample n x ε) (ha : Normal a) :
    P.Contrast x ε (shapeScalar P.M P.E a) (shapeScalar P.N P.F a) :=
  ⟨h.right.scalar ha,h.vertical_trace ha,fun _ hi =>
    (horizontal_gap hi (h.left.scalar ha).regular (h.right.scalar ha).regular).trans
      (h.angle_gaps ha).2⟩

theorem Sample.base_cost (h : P.Sample n x ε) :
    ε^2 * (P.curvature x + P.weighted x) ≤ P.rawControl x ε ∧
    P.difference x * bound x ε ≤ P.rawControl x ε ∧
    ε^2 * P.gradients x ≤ P.rawControl x ε ∧
    P.first x ≤ P.rawControl x ε := by
  have ht := mul_le_of_le_one_left (P.curvature_nonneg x) h.tiny
  have ha := mul_nonneg (sq_nonneg ε) (P.weighted_nonneg x)
  have hb := mul_nonneg (sq_nonneg ε) (P.gradients_nonneg x)
  have hc := P.first_nonneg x
  have hd := P.curvature_nonneg x
  have hg : P.difference x * bound x ε ≤ ε^2 * P.weighted x := by
    have hw : loss x ≤ loss x^2 := by nlinarith only [loss_large h.region]
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
      (P.difference_nonneg x)) (sq_nonneg ε)
    unfold weighted bound
    linarith only [hu]
  unfold rawControl envelopeCost
  constructor
  · linarith only [ht,hb,hc]
  exact ⟨by linarith only [hg,hb,hc,hd],by linarith only [ha,hc,hd],
    by linarith only [ha,hb,hd]⟩

theorem first_components (P : Face) (x : Vec) {i : Slot} (hi : Horizontal i) :
    P.drift i 0 x ^ 2 ≤ P.first x ∧ normSq (P.boost x) ≤ P.first x := by
  unfold first square
  rcases hi with rfl|rfl <;> constructor <;>
    linarith only [sq_nonneg (P.drift 2 0 x),sq_nonneg (P.drift 3 0 x),normSq_nonneg (P.boost x)]

end Face
end Vacuum.Cap.Comparison
