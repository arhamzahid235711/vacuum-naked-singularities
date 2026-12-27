module

public import Vacuum.Global.RimCoordinates

/-!
# A regular entering arc from the vertical coordinate line
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Cone.Marked

variable {X I B E : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [NormedAddCommGroup E] {M : Ambient X I} {a : X → B} {p : B}
  (P : Marked a E)

theorem tx_at {z : Half E} (hz : z ∈ P.chart.source) :
    P.tx (P.chart z) = (‖z.2‖+(z.1 : ℝ),z.2) := by
  rw [tx,t,P.x_at hz,P.τ_at hz]

theorem tx_zero (x : E) : P.tx (P.chart (toCone x)) = (‖x‖,x) :=
  Prod.ext (P.marked _) (P.x_at (P.cone _))

def rises (x : E) (s : ℝ) : Half E := (s.toNNReal,x)

theorem raised (x : E) : ContinuousAt (P.chart ∘ rises x) (0:ℝ) := by
  have ho : rises x 0 ∈ P.chart.source := by simpa [rises,toCone] using P.cone x
  exact (P.chart.continuousAt ho).comp
    (continuous_real_toNNReal.continuousAt.prodMk continuousAt_const)

namespace Coordinates
variable [NormedSpace ℝ E] [Nonempty X] {P} {S : Rim M a p}

theorem entry (H : P.Coordinates S) (hp : p ∈ P.mark) : Nonempty S.Entry := by
  obtain ⟨x,rfl⟩ := hp
  let q := P.chart (toCone x)
  let δ := P.chart ∘ rises x
  let γ := Function.invFun a ∘ δ
  let σ (s : ℝ) := H.inv (‖x‖+s,x)
  have hδ : Tendsto δ (𝓝 0) (𝓝 q) := by
    have he : δ 0 = q := by simp [δ,rises,q,toCone]
    exact he ▸ (P.raised x).tendsto
  have h₀ : ∀ᶠ t in 𝓝 (0:ℝ), rises x t ∈ P.chart.source :=
    ((continuous_real_toNNReal.prodMk (continuous_const (y := x))).continuousAt
      (x := (0:ℝ))).eventually (P.chart.open_source.eventually_mem
        (by simpa [rises,toCone] using P.cone x))
  have ha (t : ℝ) (hr : rises x t ∈ P.chart.source) (ht : 0 < t) : a (γ t) = δ t :=
    Function.invFun_eq (P.inside hr (Real.toNNReal_pos.mpr ht))
  have hγ : Tendsto (a ∘ γ) (𝓝[>] 0) (𝓝 q) := by
    apply (hδ.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,h₀.filter_mono nhdsWithin_le_nhds] with t ht hr
    exact (ha _ hr ht).symm
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → M.base S.i (γ t) = σ t := by
    filter_upwards [h₀,hδ.eventually S.chart,hδ.eventually H.inverse] with t hr hc hi ht
    have hh := (hc _ (ha _ hr ht)).2
    change M.base S.i (γ t) = H.inv (‖x‖+t,x)
    have he' : P.tx (δ t) = (‖x‖+t,x) := by
      rw [show δ t = P.chart (rises x t) from rfl,P.tx_at hr]
      simp only [rises,Real.coe_toNNReal _ ht.le]
    rw [← he',hi]
    exact hh
  have hr : ContDiffAt ℝ 1 σ 0 := by
    have hf : ContDiffAt ℝ 1 H.inv ((fun s => (‖x‖+s,x)) 0) := by
      have hh : ContDiffAt ℝ 1 H.inv (P.tx (P.chart (toCone x))) := H.inv_regular
      rwa [P.tx_zero,← show ‖x‖ + (0:ℝ) = ‖x‖ from add_zero _] at hh
    exact hf.comp (f := fun s => (‖x‖+s,x)) 0 ((contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_const)
  have hd : ContinuousAt (deriv σ) 0 :=
    (hr.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := (1:ℝ)))
  refine ⟨γ,deriv σ,deriv σ 0,hγ,?_,hd.continuousWithinAt⟩
  filter_upwards [he.eventually_nhds.filter_mono nhdsWithin_le_nhds,
    (hr.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hd' hp
  refine (hd'.differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [ht,eventually_gt_nhds (show 0 < t from hp)] with s hs h
  exact hs h

end Coordinates
end Vacuum.Global.Cone.Marked
