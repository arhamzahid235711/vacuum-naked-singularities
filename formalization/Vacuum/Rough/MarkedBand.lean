module

public import Vacuum.Rough.Stationary
public import Vacuum.Rough.Exterior
public import Vacuum.Rough.Forcing

/-!
# The full cut, in marked affine and angular measure

There is no raywise lower bound in this argument. One restriction on
the angular marking is geometric: the stationary area pushed forward
under the marking has bounded density with respect to the marked area.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Vacuum.Rough.Polar

variable {a : Area} {B : Drift a} {κ : ℝ}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {D E : Type*} [TopologicalSpace D] [MeasurableSpace D] [NormedAddCommGroup E]
  {μ : Measure D} {T : Terminal B κ W} {R : ℝ × D → E}

structure Marking (a : Area) (μ : Measure D) where
  dir : Point → D
  meas : Measurable dir
  cont : ContinuousOn dir box
  bound : ∃ M : ENNReal, M ≠ ⊤ ∧ a.vol.map dir ≤ M • μ

structure Exterior (T : Terminal B κ W) (m : Marking a μ) (R : ℝ × D → E) where
  a₀ : ℝ
  b : ℝ
  c : ℝ
  C : ℝ
  Λ : Point → ℝ → ℝ
  width : 0 < b
  terminal : b ≤ a₀
  lower : 0 < c
  cont : ContinuousOn (fun q : Band => Λ q.2 q.1) (slab b)
  regular : ∀ p ∈ inside, ∀ z ∈ Ioo 0 b, DifferentiableAt ℝ (Λ p) z
  speed : ∀ p ∈ inside, ∀ z ∈ Ioo 0 b, c*z^(-2*κ) ≤ deriv (Λ p) z
  comparison : ∀ p ∈ inside, ∀ z ∈ Ioo 0 b,
    ‖T.frozen.leading a₀ (z,p)‖ ≤ C * (‖R (Λ p z,m.dir p)‖ + z ^ (-(1:ℝ)/10))

namespace Exterior
variable {m : Marking a μ} (J : Exterior T m R) {K : Set (ℝ × D)}

/-- Compactness puts an entire one-sided band in any neighborhood of
the cut, even when the origin of the affine clock varies with angle. -/
theorem collar (hk : IsOpen K) (hc : ∀ p ∈ box, (J.Λ p 0,m.dir p) ∈ K) :
    ∃ d ∈ Ioc (0:ℝ) J.b, Clock inside (Prod.map id m.dir ⁻¹' K) J.Λ d κ J.c := by
  let g : Band → ℝ × D := fun q => (J.Λ q.2 q.1, m.dir q.2)
  have hg : ContinuousOn g (slab J.b) :=
    J.cont.prodMk (m.cont.comp continuous_snd.continuousOn fun _ h => h.2)
  obtain ⟨V,hv,he⟩ := continuousOn_iff'.mp hg K hk
  have hsub : ({0} : Set ℝ) ×ˢ box ⊆ V := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    have hz : t = 0 := ht
    subst t
    have hmem : ((0:ℝ),p) ∈ g ⁻¹' K ∩ slab J.b :=
      ⟨hc p hp,⟨left_mem_Icc.mpr J.width.le,hp⟩⟩
    rw [he] at hmem
    exact hmem.1
  obtain ⟨X,Y,hx,_,hzero,hY,hxy⟩ := generalized_tube_lemma isCompact_singleton compact hv hsub
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hx 0 (hzero rfl)
  refine ⟨min J.b ε,⟨lt_min J.width hε,min_le_left _ _⟩,J.lower,?_,?_,?_⟩
  · intro p hp z hz
    have hx' : z ∈ X := hball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hz.1]
      exact hz.2.trans_le (min_le_right _ _))
    have hh : (z,p) ∈ V ∩ slab J.b :=
      ⟨hxy ⟨hx',hY (contained hp)⟩,⟨hz.1.le,hz.2.le.trans (min_le_left _ _)⟩,contained hp⟩
    rw [← he] at hh
    exact hh.1
  · exact fun p hp z hz => J.regular p hp z ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩
  exact fun p hp z hz => J.speed p hp z ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩

variable [SFinite μ] [OpensMeasurableSpace (ℝ × D)]

theorem singular {F : Fields a} {d : Scalar} (h : Excitation B κ F d T.F)
    (hk : IsOpen K) (hc : ∀ p ∈ box, (J.Λ p 0,m.dir p) ∈ K)
    (hκ : 0 < κ) (he : 6*κ ≤ 1) :
    ¬ IntegrableOn (fun q => ‖R q‖^2) K (volume.prod μ) := by
  have hm : MeasurePreserving (Prod.map (id : ℝ → ℝ) m.dir) (volume.prod a.vol)
      (volume.prod (a.vol.map m.dir)) :=
    (MeasurePreserving.id _).prod (MeasurePreserving.mk m.meas rfl)
  obtain ⟨M,hM,hν⟩ := m.bound
  apply replace_area _ hM hν
  intro hi
  have hu := ((hm.restrict_preimage hk.measurableSet).integrable_comp
    hi.aestronglyMeasurable).mpr hi
  obtain ⟨b,hb,hc'⟩ := J.collar hk hc
  have hv : ∀ᵐ p ∂a.vol, p ∈ inside :=
    (withDensity_absolutelyContinuous cyl (fun p => ENNReal.ofReal (a.w p))).ae_le ae
  have hG : Excitation B κ F d (T.M 0) := by
    refine ⟨h.div,h.ray,h.spin,h.expansion,h.remainder,?_⟩
    intro p hp
    rw [T.init hp]
    exact h.start p hp
  have hp : 0 < T.frozen.coefficient J.a₀ :=
    mul_pos (Real.rpow_pos_of_pos (J.width.trans_le J.terminal) _)
      (hG.positive hκ (T.M_cont le_rfl))
  exact non_square (R := R ∘ Prod.map id m.dir) hc' hv
    (hm.measurable hk.measurableSet) hb.1 he
    (T.frozen.leading_meas (hb.2.trans J.terminal))
    (fun p hp z hz => J.comparison p hp z ⟨hz.1,hz.2.trans_le hb.2⟩) hp
    (fun z hz => T.frozen.leading_energy hz.1 ((hz.2.le.trans hb.2).trans J.terminal)) hu

theorem non_square_on {F : Fields a} {d : Scalar} (h : Excitation B κ F d T.F)
    (hc : ∀ p ∈ box, (J.Λ p 0,m.dir p) ∈ interior K)
    (hκ : 0 < κ) (he : 6*κ ≤ 1) :
    ¬ IntegrableOn (fun q => ‖R q‖^2) K (volume.prod μ) :=
  fun hi => J.singular h isOpen_interior hc hκ he (hi.mono_set interior_subset)

end Exterior
end Vacuum.Rough.Polar
