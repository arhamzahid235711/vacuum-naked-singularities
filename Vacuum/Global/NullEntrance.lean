module

public import Vacuum.Global.NullNormal
public import Vacuum.Global.NullPropagation

/-!
# Local entry of a cut normal into the physical spacetime

A regular collar is only required near a single nonvertex cut point.
The metric equality on its open physical side gives equality of the
Christoffel symbols. A phase-space ODE and the strictly transverse
derivative of the defining function give a positive physical arc.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem strict_entrance {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {f : ℝ → ℝ}
    (hf : f 0 = 0) (hd : HasDerivWithinAt f c (Icc 0 b) 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f s := by
  have hmem : Icc 0 b \ {0} ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [Icc_mem_nhdsGT hb,eventually_mem_nhdsWithin] with s hs hs'
    exact ⟨hs,ne_of_gt hs'⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_le_of_mem hmem)
  filter_upwards [hh.eventually (eventually_gt_nhds hc),eventually_mem_nhdsWithin] with s hs hs'
  rw [slope_def_field,hf,sub_zero,sub_zero] at hs
  simpa using (lt_div_iff₀ hs').mp hs

namespace CoordinateData
variable {D : CoordinateData} {y : R4}

def spray (D : CoordinateData) (z : R4 × R4) : R4 × R4 := (z.2,D.acceleration z.1 z.2)

theorem spray_regular (h : ContDiffAt ℝ 1 D.Γ y) (v : R4) :
    ContDiffAt ℝ 1 D.spray (y,v) := by
  have hΓ := h.comp (y,v) contDiffAt_fst
  exact contDiffAt_snd.prodMk ((hΓ.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

variable {S : Set ℝ} {α : ℝ → R4 × R4} {t : ℝ}

theorem phase_square (hL : D.LeviAt (α t).1)
    (h : HasDerivWithinAt α (D.spray (α t)) S t) :
    HasDerivWithinAt (fun u => D.g (α u).1 (α u).2 (α u).2) 0 S t := by
  have hx : HasDerivWithinAt (fun u => (α u).1) (α t).2 S t :=
    (ContinuousLinearMap.fst ℝ R4 R4).hasFDerivAt.comp_hasDerivWithinAt t h
  have hv : HasDerivWithinAt (fun u => (α u).2) (D.acceleration (α t).1 (α t).2) S t :=
    (ContinuousLinearMap.snd ℝ R4 R4).hasFDerivAt.comp_hasDerivWithinAt t h
  have hg := hL.deriv.hasFDerivAt.comp_hasDerivWithinAt
    (𝕜 := ℝ) (E := Bilinear4) (f := fun u => (α u).1) (l := D.g) t hx
  have hd := (hg.clm_apply hv).clm_apply hv
  simpa [acceleration, hL.compat] using hd

theorem phase_time (hL : D.LeviAt (α t).1)
    (h : HasDerivWithinAt α (D.spray (α t)) S t) :
    ContinuousWithinAt (fun u => D.g (α u).1 (D.T (α u).1) (α u).2) S t := by
  have hx := h.continuousWithinAt.fst
  have hg : ContinuousWithinAt (fun u => D.g (α u).1) S t := hL.metric.tendsto.comp hx
  have hT : ContinuousWithinAt (fun u => D.T (α u).1) S t := hL.time.tendsto.comp hx
  exact (hg.clm_apply hT).clm_apply h.continuousWithinAt.snd

end CoordinateData

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I)

/-- A cut point in a regular extension chart identified, on the strictly
positive side of a defining function, with a physical chart. The outgoing
affine generator and the screen are given at this point alone. -/
structure CutPoint where
  i : I
  D : CoordinateData
  U : Set R4
  x : R4
  σ : R4 → ℝ
  screen : NullScreen (D.g x) (D.T x)
  openU : IsOpen U
  mem : x ∈ U
  regular : ∀ y ∈ U, D.LeviAt y ∧ ContDiffAt ℝ 1 D.Γ y
  cont : ContinuousOn σ U
  boundary : σ x = 0
  deriv : DifferentiableAt ℝ σ x
  outward : ∃ c > (0 : ℝ), ∀ v, fderiv ℝ σ x v = -c * D.g x screen.L v
  inside : ∀ y ∈ U, 0 < σ y → y ∈ (A.base i).target ∧
    (A.data i).g y = D.g y ∧ D.g y (D.T y) ((A.data i).T y) < 0

namespace CutPoint
variable {A} (p : A.CutPoint)

theorem agree {y : R4} (hy : y ∈ p.U) (hs : 0 < p.σ y) :
    IsometryJet (A.data p.i) p.D id y := by
  obtain ⟨hi,_,ht⟩ := p.inside y hy hs
  refine ⟨(A.regular p.i y hi).1,(p.regular y hy).1,contDiffAt_id,?_,by simpa⟩
  have hc := p.cont.continuousAt (p.openU.mem_nhds hy)
  filter_upwards [p.openU.mem_nhds hy,hc.eventually (eventually_gt_nhds hs)] with z hz hz'
  intro u v
  simp [(p.inside z hz hz').2.1]

theorem spray_eq {z : R4 × R4} (hy : z.1 ∈ p.U) (hs : 0 < p.σ z.1) :
    A.spray p.i z = p.D.spray z := by
  have h := (p.agree hy hs).connection z.2 z.2
  have hz : fderiv ℝ (id : R4 → R4) = fun _ => ContinuousLinearMap.id ℝ R4 := by
    ext; simp
  have hh : p.D.Γ z.1 z.2 z.2 = (A.data p.i).Γ z.1 z.2 z.2 := by simpa [hz] using h
  simp [PhysicalAtlas.spray,CoordinateData.spray,CoordinateData.acceleration,hh]

/-- The collar part of the inward normal. -/
structure Arc (a : ℝ) (α : ℝ → R4 × R4) : Prop where
  pos : 0 < a
  initial : α 0 = (p.x,p.screen.normal)
  patch : ∀ t ∈ Icc (0 : ℝ) a, (α t).1 ∈ p.U
  phase : ∀ t ∈ Icc (0 : ℝ) a,
    HasDerivWithinAt α (p.D.spray (α t)) (Icc 0 a) t
  enter : ∀ t ∈ Ioc (0 : ℝ) a, 0 < p.σ (α t).1


theorem exists_arc : ∃ a α, p.Arc a α ∧
    ∀ t ∈ Ioc (0 : ℝ) a, p.D.null (α t).1 (α t).2 := by
  let N := p.screen.normal
  obtain ⟨b,hb,hex⟩ := local_ode (CoordinateData.spray_regular (p.regular _ p.mem).2 N)
    (U := p.U ×ˢ univ) (mem_nhds_prod_iff.mpr
      ⟨_,p.openU.mem_nhds p.mem,_,univ_mem,Subset.rfl⟩)
  obtain ⟨α,h₀,h⟩ := hex.self_of_nhds
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : (α t).1 ∈ p.U := (h t ht).1.1
  have hzero := left_mem_Icc.mpr hb.le
  have hvel : HasDerivWithinAt (fun u => (α u).1) (α 0).2 (Icc 0 b) 0 :=
    (ContinuousLinearMap.fst ℝ R4 R4).hasFDerivAt.comp_hasDerivWithinAt 0 (h _ hzero).2
  have hd : DifferentiableAt ℝ p.σ (α 0).1 := by rw [h₀]; exact p.deriv
  have hσ := hd.hasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ)
    (f := fun u => (α u).1) (l := p.σ) 0 hvel
  obtain ⟨c,hc,hdc⟩ := p.outward
  have hpos : 0 < fderiv ℝ p.σ (α 0).1 (α 0).2 := by
    rw [h₀]
    change 0 < fderiv ℝ p.σ p.x p.screen.normal
    rw [hdc,p.screen.is_normal.scale]
    linarith
  have hen := strict_entrance hb hpos (by simpa [h₀] using p.boundary) hσ
  have hnull (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
      p.D.g (α t).1 (α t).2 (α t).2 = 0 := by
    have he := constant_of_derivative_zero isPreconnected_Icc
      (fun y hy => CoordinateData.phase_square (p.regular _ (hz y hy)).1 (h y hy).2) ht hzero
    rw [he,h₀]
    exact p.screen.is_normal.null.1
  have hf : 0 > p.D.g (α 0).1 (p.D.T (α 0).1) (α 0).2 := by
    rw [h₀]
    exact p.screen.is_normal.null.2
  have ht := CoordinateData.phase_time (p.regular _ (hz 0 hzero)).1 (h _ hzero).2
  have hneg := (ht.eventually (eventually_lt_nhds hf)).filter_mono
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hb))
  obtain ⟨a,ha,har⟩ := (nhdsGT_basis_Ioc _).eventually_iff.mp
    (hen.and (hneg.and (Icc_mem_nhdsGT hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc 0 b)))
  have hab : a ≤ b := (har (right_mem_Ioc.mpr ha)).2.2.2
  have hsub : Icc (0 : ℝ) a ⊆ Icc 0 b := Icc_subset_Icc_right hab
  exact ⟨a,α,⟨ha,h₀,fun t ht => hz t (hsub ht),
    fun t ht => (h t (hsub ht)).2.mono hsub,fun _ ht => (har ht).1⟩,
    fun t ht => ⟨hnull t (har ht).2.2,(har ht).2.1⟩⟩

def lift (α : ℝ → R4 × R4) : ℝ → P := (A.bundle p.i).symm ∘ α

variable {p} {a t : ℝ} {α : ℝ → R4 × R4}
namespace Arc

theorem target (h : p.Arc a α) (ht : t ∈ Ioc (0 : ℝ) a) :
    α t ∈ (A.bundle p.i).target := by
  rw [A.target]
  exact ⟨(p.inside _ (h.patch t (Ioc_subset_Icc_self ht)) (h.enter _ ht)).1,mem_univ _⟩

theorem geodesic (h : p.Arc a α) : A.Geodesic (Ioc 0 a) (p.lift α) := by
  apply A.geodesic_of_coordinates
  intro t ht
  have hh := Ioc_subset_Icc_self ht
  rw [p.spray_eq (h.patch t hh) (h.enter t ht)]
  exact ⟨h.target ht,(h.phase t hh).mono Ioc_subset_Icc_self⟩

theorem physical_null (h : p.Arc a α) (ht : t ∈ Ioc (0 : ℝ) a)
    (hv : p.D.null (α t).1 (α t).2) :
    A.Null (p.lift α t) := by
  have hi : p.lift α t ∈ (A.bundle p.i).source := (A.bundle p.i).map_target (h.target ht)
  have he : A.bundle p.i (p.lift α t) = α t := (A.bundle p.i).right_inv (h.target ht)
  apply (A.null_iff hi).mpr
  rw [← A.fst p.i _ hi,he]
  apply (p.agree (h.patch _ (Ioc_subset_Icc_self ht)) (h.enter _ ht)).null_pull
  simpa using hv

end Arc
end CutPoint
end PhysicalAtlas
end Vacuum.Global
