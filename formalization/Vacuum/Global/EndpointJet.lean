module

public import Vacuum.Global.RadialFlow

/-!
# The first derivative of the geodesic endpoint map

Reparametrization and uniqueness recover the vertical derivative from
the initial velocity. The horizontal derivative follows from rest
solutions at every nearby base point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.CoordinateData
variable {D : CoordinateData} {p : R4} {F : FanMap} {z : Phase}

theorem Radial.scaled_endpoint (h : D.Radial F z) {s : ℝ} (hs : |s| ≤ 1)
    (h' : D.Radial F (scaleV s z)) :
    F (1,scaleV s z) = scaleV s (F (s,z)) := by
  let α (t : ℝ) := scaleV s (F (0+s*t,z))
  have hα : α 0 = scaleV s z := by simp only [α,mul_zero,add_zero,h.initial]
  have hi : Icc (0:ℝ) 1 ⊆ Ioo (-2) 2 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt α (D.spray (α t)) t := by
    refine scale_segment (r := 0) (s := s) (α := fun u => F (u,z)) (h.deriv _ ?_)
    rw [zero_add]
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_lt (hs.trans_lt (by norm_num))
  simpa only [α,mul_one,zero_add] using
    h'.unique isPreconnected_Icc hi (by simp) hα hd (right_mem_Icc.mpr zero_le_one)

namespace Fan
variable (G : D.Fan p)

def exp (z : Phase) : R4 := (G.flow (1,z)).1

def ends (z : Phase) : Phase := (z.1,G.exp z)

theorem exp_regular : ContDiffAt ℝ 3 G.exp (p,0) :=
  ((G.near.self_of_nhds.regular 1 (by norm_num)).comp
    (f := fun y => (1,y)) _ (contDiffAt_const.prodMk contDiffAt_id)).fst

theorem exp_rest : ∀ᶠ x in 𝓝 p, G.exp (x,0) = x := by
  have ht : Tendsto (fun x : R4 => (x,(0:R4))) (𝓝 p) (𝓝 (p,(0:R4))) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually G.near] with x hx
  exact congrArg Prod.fst (hx.rest (by norm_num : (1:ℝ) ∈ Ioo (-2) 2))

theorem exp_deriv : HasFDerivAt G.exp (fderiv ℝ G.exp (p,0)) (p,0) :=
  (G.exp_regular.differentiableAt (by norm_num)).hasFDerivAt

theorem exp_horizontal (u : R4) : fderiv ℝ G.exp (p,0) (u,0) = u := by
  let α (s : ℝ) := p + s • u
  have hα : HasDerivAt α u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p
  have hz : α 0 = p := by simp [α]
  have h := hα.prodMk (hasDerivAt_const (0:ℝ) (0:R4))
  have hG : HasFDerivAt G.exp (fderiv ℝ G.exp (p,0)) (α 0,0) := by rw [hz]; exact G.exp_deriv
  have hc : Tendsto α (𝓝 0) (𝓝 p) := hz ▸ hα.continuousAt.tendsto
  exact (hG.comp_hasDerivAt (l := G.exp) _ h).unique
    (hα.congr_of_eventuallyEq (hc.eventually G.exp_rest))

theorem vertical_small {v : R4} (hv : D.Radial G.flow (p,v)) :
    fderiv ℝ G.exp (p,0) (0,v) = v := by
  let α (s : ℝ) := (p,s • v)
  have hα : HasDerivAt α (0,v) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) p).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have hz : α 0 = (p,0) := by simp [α]
  have ht : Tendsto α (𝓝 0) (𝓝 (p,0)) := hz ▸ hα.continuousAt.tendsto
  have he : G.exp ∘ α =ᶠ[𝓝 0] fun s => (G.flow (s,p,v)).1 := by
    filter_upwards [ht.eventually G.near,Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num)
      (show (0:ℝ) < 1 by norm_num)] with s hs h
    have hq := congrArg Prod.fst (hv.scaled_endpoint (abs_le.mpr h) hs)
    exact hq
  have h₀ := (ContinuousLinearMap.fst ℝ R4 R4).hasFDerivAt.comp_hasDerivAt _
    (hv.deriv 0 (by norm_num))
  change HasDerivAt (fun s => (G.flow (s,p,v)).1) (G.flow (0,p,v)).2 0 at h₀
  rw [hv.initial] at h₀
  have hu := G.exp_deriv
  have hh : HasFDerivAt G.exp (fderiv ℝ G.exp (p,0)) (α 0) := by rw [hz]; exact hu
  exact (hh.comp_hasDerivAt _ hα).unique (h₀.congr_of_eventuallyEq he)

theorem exp_vertical (v : R4) : fderiv ℝ G.exp (p,0) (0,v) = v := by
  have ht : Tendsto (fun s : ℝ => (p,s • v)) (𝓝 0) (𝓝 (p,0)) := by
    have ht : Continuous (fun s : ℝ => (p,s • v)) := by fun_prop
    simpa using ht.tendsto (0:ℝ)
  obtain ⟨s,h,hne⟩ := (((ht.eventually G.near).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).and eventually_mem_nhdsWithin).exists
  apply smul_right_injective R4 (show s ≠ 0 from hne)
  dsimp only
  rw [← map_smul]
  simpa using G.vertical_small h

def endLinear : Phase ≃L[ℝ] Phase :=
  (ContinuousLinearEquiv.refl ℝ R4).skewProd (ContinuousLinearEquiv.refl ℝ R4)
    (ContinuousLinearMap.id ℝ R4)

theorem ends_deriv : HasFDerivAt G.ends endLinear.toContinuousLinearMap (p,0) := by
  convert (hasFDerivAt_fst (𝕜 := ℝ) (p := (p,(0:R4)))).prodMk G.exp_deriv using 1
  · rfl
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  refine Prod.ext rfl ?_
  change v + u = fderiv ℝ G.exp (p,0) (u,v)
  rw [show (u,v) = ((0,v) : Phase) + (u,0) by simp,map_add,G.exp_vertical,G.exp_horizontal]

end Fan
end Vacuum.Global.CoordinateData
