module

public import Vacuum.Band.Jet

/-!
# Continuous first-order terms in the Hessian

The unbounded differential and its bounded correction are never
multiplied. The correction includes connection terms. The estimate
is made on each entire generator before passing to product volume.
-/

@[expose] public section
noncomputable section
open Metric Set Filter MeasureTheory Topology

namespace Vacuum.Band

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Hess (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] E

def corrected (B : Jet X E → Hess X E) (f : ℝ × X → E) (z : ℝ × X) :=
  hessian f z + B (lift f z)

variable {l : Filter ι} {K : Set X} {A L σ p : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
  {g : ℝ × X → E} {G : ι → ℝ × X → E} {B : Jet X E → Hess X E}

theorem PowerBound.corrected {R : ℝ} (h : PowerBound K A L σ c (fderiv ℝ g))
    (hr : 0 ≤ R) (hb : ∀ z ∈ cylinder K, ‖B (lift g z)‖ ≤ R) (x : ↥K) :
    MovingCut.Envelope (Icc 0 1) 1 (A + R) σ (c x.val)
      (fun t => Band.corrected B g (t,x.val)) := by
  intro t ht hne hn
  have hz : (t,x.val) ∈ cylinder K := ⟨ht,x.property⟩
  simp only [Band.corrected,add_mul,← Real.dist_eq]
  refine (norm_add_le (hessian g (t,x.val)) (B (lift g (t,x.val)))).trans ?_
  exact add_le_add (h.bound _ hz hne)
    ((hb _ hz).trans (le_mul_of_one_le_right hr
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (dist_pos.mpr hne)
        (by rw [Real.dist_eq];exact hn.le) (sub_nonpos.mpr h.subunit))))

theorem TwoJets.correction (h : TwoJets l K A L σ d c G g) (hb : Continuous B) :
    TendstoUniformlyOn (fun i z => B (lift (G i) z)) (fun z => B (lift g z)) l (cylinder K) :=
  Geometry.compact_composition h.modulus.compact h.modulus.uniform
    h.modulus.continuous B (fun _ _ => hb.continuousAt)

theorem TwoJets.corrected_cont (h : TwoJets l K A L σ d c G g) (hb : Continuous B) :
    ∀ᶠ i in l, ContinuousOn (corrected B (G i)) (cylinder K) := by
  filter_upwards [h.gradient.regular,h.modulus.approx] with i hi ha
  exact hi.add (hb.comp_continuousOn ha)


variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]

theorem TwoJets.corrected_rays (h : TwoJets l K A L σ d c G g)
    (hb : Continuous B) (hp : 1 ≤ p) (hσ : 0 < 1 - p * (1 - σ)) :
    MovingCut.RayLimit l (Icc 0 1) p
      (fun i (x : ↥K) t => corrected B (G i) (t,x.val))
      (fun (x : ↥K) t => corrected B g (t,x.val)) := by
  have hc : ContinuousOn (fun z => B (lift g z)) (cylinder K) :=
    hb.comp_continuousOn h.modulus.continuous
  have hu := h.correction hb
  obtain ⟨R,hr,hg,hG⟩ := range_bound (E := Hess X E) h.modulus.compact hc hu
  have ht := h.gradient
  apply MovingCut.strong measurableSet_Icc isCompact_Icc.measure_ne_top hp hσ
    (add_nonneg ht.ref.nonneg hr.le) zero_lt_one
    (c := fun i x => d i x.val) (d := fun x => c x.val)
  · filter_upwards [ht.app,hG] with i hi hh
    exact hi.corrected hr.le (B := B) hh
  · exact ht.ref.corrected hr.le hg
  · filter_upwards [h.corrected_cont hb] with i hi x
    have pull : MapsTo (fun u => (u,x.val)) (Icc 0 1) (cylinder K) :=
      fun _ hz => ⟨hz,x.property⟩
    have hpull : ContinuousOn (fun u : ℝ => (u,x.val)) (Icc 0 1) :=
      continuousOn_id.prodMk continuousOn_const
    have hm := (hi.comp hpull pull).aestronglyMeasurable
      (μ := volume) measurableSet_Icc
    have hl := (hc.comp hpull pull).aestronglyMeasurable
      (μ := volume) measurableSet_Icc
    have hh := ((measurable_fderiv ℝ (fderiv ℝ g)).comp
      (measurable_prodMk_right (y := x.val))).aestronglyMeasurable
      (μ := volume.restrict (Icc 0 1))
    exact (hm.sub (hh.add hl)).norm.aemeasurable
  · intro r hr
    filter_upwards [tendstoUniformlyOn_iff.mp ht.shift r hr] with i hi x
    simpa only [Real.dist_eq,abs_sub_comm (c x.val)] using hi x.val x.property
  · intro r hr ε he
    have ha := (ht.derivative r hr).add
      (hu.mono (fun z hz => hz.1))
    filter_upwards [tendstoUniformlyOn_iff.mp ha ε he] with i hi x t ht hs
    rw [← dist_eq_norm,dist_comm]
    exact (hi (t,x.val) ⟨⟨ht,x.property⟩,by simpa [Real.dist_eq] using hs⟩).le

theorem TwoJets.corrected_joint [NeBot l] {ν : Measure X} [ν.IsAddHaarMeasure] [SFinite ν]
    (h : TwoJets l K A L σ d c G g) (hb : Continuous B)
    (hp : 1 ≤ p) (hσ : 0 < 1 - p * (1 - σ)) :
    StrongLp l (chart ν K) p (fun i => corrected B (G i)) (corrected B g) :=
  StrongLp.of_rays h.gradient.compact (h.corrected_cont hb)
    ((measurable_fderiv ℝ (fderiv ℝ g)).aestronglyMeasurable.add
      ((hb.comp_continuousOn h.modulus.continuous).aestronglyMeasurable
        h.modulus.compact.measurableSet))
    (zero_lt_one.trans_le hp) (h.corrected_rays hb hp hσ)

end Vacuum.Band
