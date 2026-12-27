module

public import Vacuum.Global.AdapterMetric
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Physical atlas of an open part of one spacetime chart
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

theorem self_jet {D : CoordinateData} {x : R4} (h : D.LeviAt x)
    {Φ : R4 → R4} (he : Φ =ᶠ[𝓝 x] id) : IsometryJet D D Φ x := by
  have hx : Φ x = x := he.self_of_nhds
  have hd : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ Φ y v = v := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    intro v
    rw [hy.fderiv_eq]
    simp
  refine ⟨h,hx.symm ▸ h,contDiffAt_id.congr_of_eventuallyEq he,?_,?_⟩
  · filter_upwards [he,hd] with y hy hy'
    intro u v
    rw [hy,hy',hy']
    rfl
  rw [hx,hd.self_of_nhds]
  exact h.orient

/-- Use the ordinary open-subset topology and the full Cartesian
position-velocity bundle over that open subset. -/
structure SingleChart where
  U : Set R4
  openU : IsOpen U
  inhabited : U.Nonempty
  D : CoordinateData
  regular : ∀ y ∈ U, D.LeviAt y ∧ ContDiffAt ℝ 1 D.Γ y

namespace SingleChart

def ofMetric {M : Geometry.Lorentz} {T : R4 → R4} (hT : Oriented M T)
    {U : Set R4} (hU : IsOpen U) (h : U.Nonempty) (hsub : U ⊆ M.domain) : SingleChart :=
  ⟨U,hU,h,orientedData M T,fun _ hy => hT.regular (hsub hy)⟩

variable (C : SingleChart)

def chart : OpenPartialHomeomorph C.U R4 :=
  (⟨C.U,C.openU⟩ : TopologicalSpace.Opens R4).openPartialHomeomorphSubtypeCoe
    (nonempty_subtype.mpr C.inhabited)

@[simp] theorem chart_source : C.chart.source = univ := by simp [chart]
@[simp] theorem chart_target : C.chart.target = C.U := by simp [chart]
@[simp] theorem chart_apply (x : C.U) : C.chart x = x.val := rfl

theorem id_germ (x : C.U) : C.chart ∘ C.chart.symm =ᶠ[𝓝 (C.chart x)] id := by
  have hx := C.chart.map_source (x := x) (by simp)
  filter_upwards [C.chart.open_target.mem_nhds hx] with y hy
  exact C.chart.right_inv hy

def atlas : PhysicalAtlas C.U (C.U × R4) Unit where
  π := Prod.fst
  base := fun _ => C.chart
  bundle := fun _ => C.chart.prod (OpenPartialHomeomorph.refl R4)
  data := fun _ => C.D
  cover := fun _ => ⟨(),by simp⟩
  source := by intro i p; simp
  target := by intro i; simp
  fst := by intro i p _; rfl
  regular := by
    intro _ y hy
    exact C.regular y (by simpa using hy)
  change := fun _ _ x _ _ => self_jet (C.regular _ x.property).1 (C.id_germ x)
  velocity := by
    intro _ _ p _ _
    rw [(C.id_germ p.1).fderiv_eq]
    simp

@[simp] theorem base_apply (i : Unit) (x : C.U) : C.atlas.base i x = x.val := rfl

@[simp] theorem bundle_apply (i : Unit) (p : C.U × R4) :
    C.atlas.bundle i p = (p.1.val,p.2) := rfl

@[simp] theorem base_source (i : Unit) : (C.atlas.base i).source = univ := C.chart_source
@[simp] theorem base_target (i : Unit) : (C.atlas.base i).target = C.U := C.chart_target
@[simp] theorem data (i : Unit) : C.atlas.data i = C.D := rfl

end SingleChart
end Vacuum.Global
