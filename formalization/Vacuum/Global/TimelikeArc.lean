module

public import Vacuum.Global.TimelikeControl
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Pulling the acceleration test back from an ambient C² timelike arc

All derivatives are taken in the fixed ambient parameter. C² regularity
of the pulled-back curve is deduced from the forward isometry. At the
endpoint nothing is assumed about a limiting source chart.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global

def arcAcceleration (D : CoordinateData) (y : ℝ → R4) (t : ℝ) :=
  deriv (deriv y) t + D.Γ (y t) (deriv y t) (deriv y t)

def ArcTest (D : CoordinateData) (y : ℝ → R4) (η B t : ℝ) : Prop :=
  TimelikeTest D (y t) (deriv y t) (arcAcceleration D y t) η B

theorem velocity_reg {y : ℝ → R4} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    ContDiffAt ℝ 1 (deriv y) t :=
  (hy.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem arc_derivs {y : ℝ → R4} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    (∀ᶠ s in 𝓝 t, HasDerivAt y (deriv y s) s) ∧
      HasDerivAt (deriv y) (deriv (deriv y) t) t :=
  ⟨(hy.eventually (by norm_num)).mono fun _ hs =>
    (hs.differentiableAt (by norm_num)).hasDerivAt,
    ((velocity_reg hy).differentiableAt one_ne_zero).hasDerivAt⟩

theorem acceleration_cont {D : CoordinateData} {y : ℝ → R4} {t : ℝ}
    (hy : ContDiffAt ℝ 2 y t) (h : D.RegularAt (y t)) :
    ContinuousAt (arcAcceleration D y) t := by
  have hV := velocity_reg hy
  have hA : ContinuousAt (deriv (deriv y)) t :=
    (hV.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := (1 : ℝ)))
  exact hA.add (((h.symbol.comp hy.continuousAt).clm_apply hV.continuousAt).clm_apply
    hV.continuousAt)

theorem timelike_fields_near {D : CoordinateData} {y v : ℝ → R4} {t : ℝ}
    (hy : ContinuousAt y t) (hv : ContinuousAt v t) (h : D.RegularAt (y t))
    (ht : D.timelike (y t) (v t)) :
    ∀ᶠ s in 𝓝 t, D.timelike (y s) (v s) := by
  have hg := h.metric.comp hy
  have h₁ := (hg.clm_apply hv).clm_apply hv
  have h₂ := (hg.clm_apply (h.time.comp hy)).clm_apply hv
  exact (h₁.eventually_lt continuousAt_const ht.1).and (h₂.eventually_lt continuousAt_const ht.2)

/-- Strict terminal timelikeness is enough for one test valid on a whole
neighborhood. In particular B and η are independent of the source patch. -/
theorem ambient_test {D : CoordinateData} {y : ℝ → R4} {b : ℝ}
    (hy : ContDiffAt ℝ 2 y b) (h : D.RegularAt (y b))
    (ht : D.timelike (y b) (deriv y b)) :
    ∃ η B : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 b, ArcTest D y η B s := by
  have hV := (velocity_reg hy).continuousAt
  let A := arcAcceleration D y
  have hA : ContinuousAt A b := acceleration_cont hy h
  have h₀ : ContinuousAt (fun r : ℝ => deriv y b - r • A b) 0 :=
    continuousAt_const.sub (continuousAt_id.smul continuousAt_const)
  have he := timelike_fields_near (y := fun _ => y b) continuousAt_const h₀ h
    (by simpa using ht)
  obtain ⟨η,hη,hgood⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  have hW : ContinuousAt (fun s => deriv y s - η • A s) b :=
    hV.sub ((continuousAt_const (y := η)).smul hA)
  have hW' := timelike_fields_near hy.continuousAt hW h hgood
  have hV' := timelike_fields_near hy.continuousAt hV h ht
  have hsize := (((h.metric.comp hy.continuousAt).clm_apply hV).clm_apply hV).abs
  obtain ⟨B,hB⟩ := exists_gt |D.g (y b) (deriv y b) (deriv y b)|
  refine ⟨η,B,hη,?_⟩
  filter_upwards [hV',hW',hsize.eventually_lt continuousAt_const hB] with s hs hw hb
  exact ⟨hs,hw,hb.le⟩

namespace IsometryJet
variable {A D : CoordinateData} {z y : ℝ → R4} {t η B : ℝ}

theorem inverse_germ {e : OpenPartialHomeomorph R4 R4} (h : IsometryJet A D e (z t))
    (hx : z t ∈ e.source) (hc : ContinuousAt z t)
    (he : y =ᶠ[𝓝 t] e ∘ z) (hy : ContDiffAt ℝ 2 y t) : ContDiffAt ℝ 2 z t := by
  have ey : y t = e (z t) := he.self_of_nhds
  have hm : y t ∈ e.target := ey.symm ▸ e.map_source hx
  have hz : e.symm (y t) = z t := by rw [ey,e.left_inv hx]
  obtain ⟨J,hJ⟩ := h.invertible
  have hreg : ContDiffAt ℝ 2 e.symm (y t) :=
    e.contDiffAt_symm (f₀' := J) hm (by rw [hJ,hz]; exact h.deriv) (by rw [hz]; exact h.reg)
  apply (hreg.comp t hy).congr_of_eventuallyEq
  filter_upwards [he,hc.preimage_mem_nhds (e.open_source.mem_nhds hx)] with s hs hs'
  exact ((congrArg e.symm hs).trans (e.left_inv hs')).symm

theorem arc_push {Φ : R4 → R4} (h : IsometryJet A D Φ (z t))
    (hz : ContDiffAt ℝ 2 z t) (he : y =ᶠ[𝓝 t] Φ ∘ z) :
    _root_.deriv y t = fderiv ℝ Φ (z t) (_root_.deriv z t) ∧
      arcAcceleration D y t = fderiv ℝ Φ (z t) (arcAcceleration A z t) := by
  obtain ⟨hd,hv⟩ := arc_derivs hz
  have hv' : _root_.deriv y =ᶠ[𝓝 t] fun s => fderiv ℝ Φ (z s) (_root_.deriv z s) := by
    filter_upwards [he.deriv,hd,hz.continuousAt.tendsto.eventually
      (h.reg.eventually (by norm_num))] with s he' hs hs'
    exact he'.trans (((hs'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hs).deriv)
  have hw := hv'.self_of_nhds
  have ha := ((h.J_deriv.comp_hasDerivAt t hd.self_of_nhds).clm_apply hv).congr_of_eventuallyEq hv'
  refine ⟨hw,?_⟩
  simp only [arcAcceleration,ha.deriv,hw,he.self_of_nhds,Function.comp_apply,map_add,
    ← h.connection (_root_.deriv z t) (_root_.deriv z t)]
  abel

theorem arc_pull {Φ : R4 → R4} (h : IsometryJet A D Φ (z t))
    (hz : ContDiffAt ℝ 2 z t) (he : y =ᶠ[𝓝 t] Φ ∘ z) (ht : ArcTest D y η B t) :
    ArcTest A z η B t := by
  obtain ⟨hw,ha⟩ := h.arc_push hz he
  apply h.test_pull
  unfold ArcTest at ht
  rw [hw,ha,he.self_of_nhds] at ht
  exact ht

end IsometryJet
end Vacuum.Global
