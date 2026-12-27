module

public import Vacuum.Cap.ConnectionJets

/-! Values and first conormal derivatives of the four shape components,
retaining the small angular derivative of each flat trace. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter
open scoped Topology ComplexConjugate

structure ShapeJet (f : Scalar) (x : Vec) (ε : ℝ) : Prop where
  regular : DifferentiableAt ℝ f x
  value : normSq (f x) ≤ 8 + 2*bound x ε
  vertical : normSq (du 0 f x) ≤ 128 + 8*bound x ε
  angle : ∀ i, Horizontal i → normSq (du i f x) ≤ 4*bound x ε

variable {x : Vec} {M : Lorentz} {E : Tetrad} {n : ℕ} {ε : ℝ}
    {f g : Scalar} {a : Slot}

theorem ShapeJet.congr (h : ShapeJet f x ε) (he : f =ᶠ[𝓝 x] g) : ShapeJet g x ε :=
  ⟨h.regular.congr_of_eventuallyEq he.symm,he.eq_of_nhds ▸ h.value,
    by rw [du,D_congr he.symm]; exact h.vertical,
    fun i hi => by rw [du,D_congr he.symm]; exact h.angle i hi⟩

theorem ShapeJet.conjugate (h : ShapeJet f x ε) : ShapeJet (fun y => conj (f y)) x ε :=
  ⟨cnj_diff h.regular,by rw [normSq_conj]; exact h.value,
    by rw [du,D_cnj h.regular,normSq_conj]; exact h.vertical,
    fun i hi => by rw [du,D_cnj h.regular,normSq_conj]; exact h.angle i hi⟩

theorem SmallFields.shifted (h : SmallFields M E n x ε) (j : Entry)
    (z : ℂ) (hz : normSq z ≤ 1) :
    ShapeJet (fun y => connectionField M E j y + z*rho y) x ε := by
  have ha := h.chart.annulus
  have hd := rho_coeff.diff h.chart.inside
  have he := (differentiableAt_const z).fun_mul hd
  have hh (i : Slot) :
      du i (fun y => connectionField M E j y + z*rho y) x =
        du i (connectionField M E j) x + z*du i rho x := by
    unfold du
    rw [D_add _ (h.diff j) he,D_product (differentiableAt_const z) hd,D_const,zero_mul,zero_add]
  have ht (z' : ℂ) : normSq (z*z') ≤ normSq z' := by
    rw [normSq_mul]
    exact mul_le_of_le_one_left (normSq_nonneg _) hz
  refine ⟨(h.diff j).add he,?_,?_,?_⟩
  · linarith only [h.value j,norm_add (connectionField M E j x) (z*rho x),
      (ht (rho x)).trans (radius_bounds ha).1]
  · rw [hh]
    linarith only [h.jet j (Or.inl rfl : (0:Slot) = 0 ∨ Horizontal 0),
      norm_add (du 0 (connectionField M E j) x) (z*du 0 rho x),
      (ht (du 0 rho x)).trans (radius_slope ha)]
  · intro i hi
    rw [hh,radius_angle ha hi,mul_zero,add_zero]
    exact h.jet j (Or.inr hi)

theorem SmallFields.simple (h : SmallFields M E n x ε) (j : Entry) :
    ShapeJet (connectionField M E j) x ε := by
  simpa using h.shifted j 0 (by simp)

theorem SmallFields.scalar (h : SmallFields M E n x ε) (ha : Normal a) :
    ShapeJet (shapeScalar M E a) x ε := by
  rcases ha with rfl|rfl
  · refine (h.shifted .Bbar (-1) (by simp)).congr ?_
    filter_upwards [h.chart.optical.optical_near] with y hy
    rw [trace_entry hy,neg_one_mul,sub_eq_add_neg]
  · refine (h.shifted .Cm 1 (by simp)).conjugate.congr ?_
    rw [scalarL_eq]
    refine Eventually.of_forall fun y => ?_
    change conj (onM M E y Coefficients.C - rho y + 1*rho y) = _
    rw [one_mul,sub_add_cancel]

theorem SmallFields.shear (h : SmallFields M E n x ε) (ha : Normal a) :
    ShapeJet (shapeShear M E a) x ε ∧ normSq (shapeShear M E a x) ≤ bound x ε := by
  rcases ha with rfl|rfl
  · exact ⟨h.simple .Bm,h.value .Bm⟩
  · rw [shearL_eq,normSq_conj]
    exact ⟨(h.simple .Cbar).conjugate,h.value .Cbar⟩

end Vacuum.Cap.Comparison
