module

public import Vacuum.Band.Germs

/-!
# Pairing first-order fields across a common graph
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Vacuum.Band

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {K : Set X} {A B L σ : ℝ} {c : X → ℝ} {d : ι → X → ℝ}
    {f g : ℝ × X → E} {F G : ι → ℝ × X → E} {u : ℝ × X → V} {U : ι → ℝ × X → V}

theorem PowerBound.pair (h : PowerBound K A L σ c f) (k : PowerBound K B L σ c u) :
    PowerBound K (max A B) L σ c (fun z => (f z,u z)) := by
  refine ⟨h.convex,h.nonneg.trans (le_max_left _ _),h.lip,h.pos,h.subunit,h.graph,
    h.cont.prodMk k.cont,fun z hz hn => (h.classical z hz hn).prodMk (k.classical z hz hn),?_⟩
  intro z hz hn
  rw [((h.classical z hz hn).hasFDerivAt.prodMk (k.classical z hz hn).hasFDerivAt).fderiv]
  have hw := Real.rpow_nonneg (dist_nonneg (x := z.1) (y := c z.2)) (σ-1)
  have hm := mul_nonneg (h.nonneg.trans (le_max_left A B)) hw
  refine ContinuousLinearMap.opNorm_le_bound _ hm fun v => ?_
  rw [Prod.norm_def]
  refine max_le (((fderiv ℝ f z).le_of_opNorm_le ?_) v)
    (((fderiv ℝ u z).le_of_opNorm_le ?_) v)
  · exact (h.bound _ hz hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
  · exact (k.bound _ hz hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

theorem GraphLimit.pair [NeBot l] (h : GraphLimit l K A L σ d c F f)
    (k : GraphLimit l K B L σ d c U u) :
    GraphLimit l K (max A B) L σ d c (fun i z => (F i z,U i z)) (fun z => (f z,u z)) := by
  refine ⟨h.compact,h.ref.pair k.ref,(h.app.and k.app).mono fun _ hi => hi.1.pair hi.2,
    (h.smooth.and k.smooth).mono fun _ hi z hz => (hi.1 z hz).prodMk (hi.2 z hz),
    h.shift,fun r hr => uniform_pair (h.off r hr) (k.off r hr),?_⟩
  intro r hr
  let T := {z ∈ cylinder K | r ≤ dist z.1 (c z.2)}
  have ht : IsCompact T := Clock.closed_away h.compact h.ref.graph h.ref.lip r
  let P : ((ℝ × X →L[ℝ] E) × (ℝ × X →L[ℝ] V)) ≃L[ℝ] (ℝ × X →L[ℝ] E × V) :=
    ContinuousLinearMap.prodL ℝ
  have ha := uniform_pair (h.derivative r hr) (k.derivative r hr)
  have hh := Geometry.compact_composition ht ha (ha.continuousOn (by
    apply Eventually.frequently
    filter_upwards [h.regular,k.regular] with i hi ki
    exact (hi.prodMk ki).mono (fun _ hz => hz.1))) P (fun _ _ => P.continuous.continuousAt)
  apply (hh.congr_right (g := fderiv ℝ (fun z => (f z,u z))) ?_).congr
  · filter_upwards [h.smooth,k.smooth] with i hi ki z hz
    exact (((hi z hz.1).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((ki z hz.1).differentiableAt (by simp)).hasFDerivAt).fderiv.symm
  · intro z hz
    have hn := dist_pos.mp (hr.trans_le hz.2)
    exact ((h.ref.classical z hz.1 hn).hasFDerivAt.prodMk
      (k.ref.classical z hz.1 hn).hasFDerivAt).fderiv.symm

end Vacuum.Band
