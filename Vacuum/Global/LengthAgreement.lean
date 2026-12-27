module

public import Vacuum.Global.LiftGeodesic

/-!
# Agreement of the two physical affine lengths

On regular physical data the ambient base-curve and physical bundle
definitions yield exactly the same length. In particular we may use
the former on a reference spacetime which is only C¹ away from the
regular optical strip and the latter on smooth approximants.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal
namespace Vacuum.Global.PhysicalAtlas.CutPoint

variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {A : PhysicalAtlas X P I} {p : A.CutPoint} {b : ℝ}

def initial (p : A.CutPoint) : R4 × R4 := (p.x,p.screen.normal)

theorem starts_project {f : ℝ → P} (hb : 0 < b)
    (h : p.Starts f) (hf : A.Geodesic (Ioc 0 b) f) :
    A.ambient.Starts p.i p.initial (A.π ∘ f) := by
  obtain ⟨a,α,hα,he⟩ := h
  have hU (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) a) : f t ∈ (A.bundle p.i).source := by
    rw [he ht]
    exact (A.bundle p.i).map_target (hα.target ht)
  constructor
  · filter_upwards [Ioc_mem_nhdsGT hα.pos] with t ht
    exact (A.source p.i _).mp (hU t ht)
  have hc : Tendsto α (𝓝[>] 0) (𝓝 p.initial) := by
    rw [show p.initial = α 0 from hα.initial.symm]
    exact (hα.phase 0 (left_mem_Icc.mpr hα.pos.le)).continuousWithinAt.tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hα.pos))
  apply hc.congr'
  filter_upwards [Ioc_mem_nhdsGT hα.pos,Ioo_mem_nhdsGT hb] with t ht ht'
  rw [(hf.restrict Ioo_subset_Ioc_self).open_phase isOpen_Ioo ht' (hU _ ht),he ht]
  exact ((A.bundle p.i).right_inv (hα.target ht)).symm

theorem position_entrance {α : ℝ → R4 × R4} (h₀ : α 0 = p.initial)
    (hc : Tendsto α (𝓝[>] 0) (𝓝 (α 0)))
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt α ((A.data p.i).spray (α t)) t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (α t).1 ∈ p.U ∧ 0 < p.σ (α t).1 := by
  let z (t : ℝ) := (α t).1
  let v (t : ℝ) := (α t).2
  have hx : z 0 = p.x := congrArg Prod.fst h₀
  have hv : v 0 = p.screen.normal := congrArg Prod.snd h₀
  have hz : HasDerivWithinAt z (v 0) (Ici 0) 0 :=
    entrance_derivative hc.fst_nhds hc.snd_nhds (hd.mono fun t ht =>
      (ContinuousLinearMap.fst ℝ R4 R4).hasFDerivAt.comp_hasDerivAt t ht)
  have hσ : DifferentiableAt ℝ p.σ (z 0) := hx.symm ▸ p.deriv
  have hdσ := hσ.hasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ) (f := z) (l := p.σ) 0 hz
  have hpos : 0 < fderiv ℝ p.σ (z 0) (v 0) := by
    obtain ⟨c,hc',h⟩ := p.outward
    rw [hx,hv,h,p.screen.is_normal.scale]
    linarith
  have hen := strict_entrance one_pos hpos (by rw [Function.comp_apply,hx,p.boundary])
    (hdσ.mono Icc_subset_Ici_self)
  exact Filter.Eventually.and (hc.fst_nhds.eventually
    (p.openU.eventually_mem (show z 0 ∈ p.U from hx.symm ▸ p.mem))) hen

/-- A limiting phase determines a collar arc by one-sided differentiability
and metric matching on the strictly positive side. -/
theorem arc_of_limit {α : ℝ → R4 × R4} (h₀ : α 0 = p.initial)
    (hc : Tendsto α (𝓝[>] 0) (𝓝 (α 0)))
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt α ((A.data p.i).spray (α t)) t)
    {S : Set ℝ} (hS : S ∈ 𝓝[>] (0 : ℝ)) : ∃ a, p.Arc a α ∧ Ioc 0 a ⊆ S := by
  have hen := position_entrance h₀ hc hd
  have hd' : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt α (p.D.spray (α t)) t := by
    filter_upwards [hd,hen] with t ht he
    rw [← p.spray_eq he.1 he.2]
    exact ht
  have hcont : ContinuousAt p.D.spray (α 0) := by
    rw [h₀]
    exact (CoordinateData.spray_regular (p.regular _ p.mem).2 _).continuousAt
  have hinit := entrance_derivative hc (hcont.tendsto.comp hc) hd'
  obtain ⟨a,ha,h⟩ := (nhdsGT_basis_Ioc 0).eventually_iff.mp
    (Filter.Eventually.and hS (hen.and hd'))
  refine ⟨a,⟨ha,h₀,?_,?_,fun _ ht => (h ht).2.1.2⟩,fun _ ht => (h ht).1⟩
  · intro t ht
    rcases ht.1.eq_or_lt with he|hp
    · subst t; rw [h₀]; exact p.mem
    exact (h (show t ∈ Ioc (0 : ℝ) a from ⟨hp,ht.2⟩)).2.1.1
  intro t ht
  rcases ht.1.eq_or_lt with he|hp
  · subst t; exact hinit.mono Icc_subset_Ici_self
  exact (h (show t ∈ Ioc (0 : ℝ) a from ⟨hp,ht.2⟩)).2.2.hasDerivWithinAt

theorem starts_lift {f : ℝ → X} (hb : 0 < b)
    (h : A.ambient.Starts p.i p.initial f)
    (hf : A.ambient.OpenGeodesic (Ioo 0 b) f) :
    p.Starts (A.state f) := by
  let α (t : ℝ) := if t = 0 then p.initial else A.ambient.phase p.i f t
  have h₀ : α 0 = p.initial := ite_eq_left rfl
  have hc : Tendsto α (𝓝[>] 0) (𝓝 (α 0)) := by
    rw [h₀]
    apply h.2.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (ite_eq_right (ne_of_gt ht)).symm
  let S := {t | t ∈ Ioo (0 : ℝ) b ∧ f t ∈ (A.base p.i).source}
  have hS : S ∈ 𝓝[>] (0 : ℝ) := inter_mem (Ioo_mem_nhdsGT hb) h.1
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt α ((A.data p.i).spray (α t)) t := by
    filter_upwards [hS] with t ht
    have hh : α t = A.ambient.phase p.i f t := ite_eq_right ht.1.1.ne'
    rw [hh]
    apply (hf.phase_deriv ht.1 ht.2).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht.1.1] with u hu
    exact ite_eq_right hu.ne'
  obtain ⟨a,ha,hsub⟩ := arc_of_limit h₀ hc hd hS
  refine ⟨a,α,ha,?_⟩
  intro t ht
  have hh := hsub ht
  rw [state_of_chart hf hh.1 hh.2,lift,Function.comp_apply]
  exact congrArg (A.bundle p.i).symm (ite_eq_right ht.1.ne').symm


theorem project_reaches (h : p.Reaches b) :
    A.ambient.Reaches p.i p.initial b := by
  obtain ⟨hb,f,hf,hg⟩ := h
  exact ⟨hb,_,starts_project hb hf hg,
    (hg.restrict Ioo_subset_Ioc_self).project isOpen_Ioo⟩

theorem reaches_shorter {a : ℝ} (h : A.ambient.Reaches p.i p.initial b)
    (ha : 0 < a) (hab : a < b) : p.Reaches a := by
  obtain ⟨hb,f,hf,hg⟩ := h
  exact ⟨ha,_,starts_lift hb hf hg,(geodesic_state hg).restrict
    (fun _ ht => ⟨ht.1,ht.2.trans_lt hab⟩)⟩

theorem length_eq_ambient (p : A.CutPoint) :
    p.length = A.ambient.length p.i p.initial := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun h => (project_reaches h).le_length
  apply iSup_le
  intro b
  apply iSup_le
  intro h
  by_cases hn : p.length = ∞
  · rw [hn]; exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal hn).mpr
  by_contra! hlt
  obtain ⟨a,ha,hb⟩ := exists_between hlt
  exact ha.not_ge ((ENNReal.ofReal_le_iff_le_toReal hn).mp
    (reaches_shorter h (ENNReal.toReal_nonneg.trans_lt ha) hb).le_length)

end Vacuum.Global.PhysicalAtlas.CutPoint
