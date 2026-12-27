module

public import Vacuum.Global.GaussEndpoint

/-!
# Actual fixed-end families from the exponential fan

Both endpoints vary in a full product neighborhood. In the first
variation the terminal event is held fixed and the initial velocity
is recovered from the jointly smooth logarithm.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.CoordinateData.Fan
open Geometry Variation

variable {A : CoordinateData} {M : Lorentz} {p q x : Vec} {t : ℝ} (G : A.Fan p)

def aim (q x : Vec) := G.log (x,q)
def points (q : Vec) (z : Param) := (G.arc (z.2,q) z.1).1
def velocities (q : Vec) (z : Param) := (G.arc (z.2,q) z.1).2

structure Tube (M : Lorentz) (q x : Vec) : Prop where
  smooth : ContDiffAt ℝ 3 G.log (x,q)
  ray : A.Radial G.flow (x,G.aim q x)
  terminal : G.points q (1,x) = q
  inside : ∀ t ∈ Icc (0:ℝ) 1, G.points q (t,x) ∈ M.domain

theorem tube_near (hp : p ∈ M.domain) :
    ∀ᶠ z in 𝓝 (p,p), G.Tube M z.2 z.1 := by
  have ht : Tendsto (fun z : Phase => (z.1,G.log z)) (𝓝 (p,p)) (𝓝 (p,(0:Vec))) := by
    simpa only [G.log_center] using (continuousAt_fst.prodMk G.log_regular.continuousAt).tendsto
  filter_upwards [G.near_arc,G.log_regular.eventually (by norm_num),
    ht.eventually (G.chart_tube (M.isOpen.mem_nhds hp))] with z hz hr hv
  exact ⟨hr,hz.1,hz.2,hv⟩

namespace Tube
variable {G} (h : G.Tube M q x)
include h

theorem aim_c3 : ContDiffAt ℝ 3 (G.aim q) x :=
  h.smooth.comp (f := fun x => (x,q)) x (contDiffAt_id.prodMk contDiffAt_const)

theorem reg (ht : t ∈ Ioo (-2:ℝ) 2) :
    ContDiffAt ℝ 3 (G.points q) (t,x) ∧ ContDiffAt ℝ 3 (G.velocities q) (t,x) := by
  let k (z : Param) := (z.1,z.2,G.aim q z.2)
  have hk : ContDiffAt ℝ 3 k (t,x) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (h.aim_c3.comp (f := Prod.snd) (g := G.aim q) (t,x) contDiffAt_snd))
  have hh := (h.ray.regular t ht).comp (f := k) (t,x) hk
  exact ⟨hh.fst,hh.snd⟩

theorem deriv (ht : t ∈ Ioo (-2:ℝ) 2) :
    D time (G.points q) (t,x) = G.velocities q (t,x) ∧
    D time (G.velocities q) (t,x) =
      A.acceleration (G.points q (t,x)) (G.velocities q (t,x)) := by
  have hd := h.ray.deriv t ht
  have hp := (ContinuousLinearMap.fst ℝ Vec Vec).hasFDerivAt.comp_hasDerivAt t hd
  have hv := (ContinuousLinearMap.snd ℝ Vec Vec).hasFDerivAt.comp_hasDerivAt t hd
  exact ⟨(time_derivative ((h.reg ht).1.differentiableAt (by norm_num))).unique hp,
    (time_derivative ((h.reg ht).2.differentiableAt (by norm_num))).unique hv⟩

end Tube

variable {G}
theorem fixed (hm : ∀ y ∈ M.domain, M.Γ y = A.Γ y)
    (hs : ∀ᶠ y in 𝓝 x, G.Tube M q y) :
    Fixed M (G.points q) (G.velocities q) (G.aim q) q x := by
  have h := hs.self_of_nhds
  have h₀ := congrArg Prod.fst h.ray.initial
  have h₁ := congrArg Prod.snd h.ray.initial
  refine ⟨h₀,h₁,h.terminal,?_⟩
  intro t ht
  have ht' : t ∈ Ioo (-2:ℝ) 2 := Icc_subset_Ioo (by norm_num) (by norm_num) ht
  have he : D time (G.points q) =ᶠ[𝓝 (t,x)] G.velocities q := by
    filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds ht') hs] with z hz
    exact (Tube.deriv hz.2 hz.1).1
  obtain ⟨hp,hv⟩ := h.reg ht'
  refine ⟨h.inside _ ht,hp.of_le (by norm_num),hv.differentiableAt (by norm_num),he,?_⟩
  rw [Lorentz.cov,he.self_of_nhds,(h.deriv ht').2,hm _ (h.inside _ ht),acceleration,neg_add_cancel]

theorem first (hm : ∀ y ∈ M.domain, M.Γ y = A.Γ y)
    (hs : ∀ᶠ y in 𝓝 x, G.Tube M q y) (w : Vec) :
    D w (separation M (G.aim q)) x = M.g x ((2:ℝ) • G.aim q x) w :=
  first_variation (hs.eventually_nhds.mono fun _ h => fixed hm h) w

end Vacuum.Global.CoordinateData.Fan
