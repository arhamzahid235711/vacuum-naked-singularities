module

public import Vacuum.Global.StraightGuide

/-!
# A common starting plane for transport

The entire characteristic through each point of a small neighborhood
remains in the prescribed ODE tube. At the endpoint, the time
coordinate derivative of the solution is the required field.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p U : R4} {L : R4 → ℝ} {f : R4 × E → E} {g : R4 → E}

def field (U : R4) (f : R4 × E → E) (z : R4 × E) := (U,f z)

def solves (U : R4) (f : R4 × E → E) (g : R4 → E) (x : R4) : Prop :=
  DifferentiableAt ℝ g x ∧ fderiv ℝ g x U = f (x,g x)

theorem solves.along {b : R4} {t : ℝ} (h : solves U f g (line b U t)) :
    HasDerivAt (fun u => (line b U u,g (line b U u)))
      (field U f (line b U t,g (line b U t))) t := by
  have hd := h.1.hasFDerivAt.comp_hasDerivAt t (line_deriv b U t)
  rw [h.2] at hd
  exact (line_deriv _ _ _).prodMk hd

theorem choose_plane (h : transverse L U p) {P : ℝ × R4 → Prop}
    (hp : ∀ᶠ q in 𝓝 ((0:ℝ),p), P q) :
    ∃ B : Plane, B.U = U ∧ ∀ᶠ x in 𝓝 p,
      0 < B.time x ∧ L p < L (B.base x) ∧ P (B.time x,B.base x) := by
  have ht : Tendsto (fun t : ℝ => (t,p - t • U)) (𝓝[>] 0) (𝓝 ((0:ℝ),p)) := by
    have hc : Continuous (fun t : ℝ => (t,p - t • U)) := by fun_prop
    exact (by simpa using hc.tendsto 0 :
      Tendsto (fun t : ℝ => (t,p-t • U)) (𝓝 0) (𝓝 ((0:ℝ),p))).mono_left nhdsWithin_le_nhds
  have hr := h.1.eventually (by norm_num)
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := (h.earlier.and (eventually_mem_nhdsWithin.and
    ((ht.eventually hp.eventually_nhds).and (ht.snd_nhds.eventually hr)))).exists
  let B : Plane := ⟨p,U,slope L U p,s,h.slope_eq⟩
  have h₀ : (B.time p,B.base p) = (s,p-s • U) := by
    change (B.time B.p,B.base B.p) = _
    rw [B.time_center,B.base_center]
  have hnb : Tendsto (fun x => (B.time x,B.base x)) (𝓝 p) (𝓝 (s,p-s • U)) := by
    rw [← h₀]
    exact (B.time_smooth.continuous.prodMk B.base_smooth.continuous).tendsto p
  refine ⟨B,rfl,?_⟩
  have hl : Tendsto (fun x => L (B.base x)) (𝓝 p) (𝓝 (L (p-s • U))) :=
    h₃.continuousAt.tendsto.comp hnb.snd_nhds
  exact (hnb.fst_nhds.eventually (eventually_gt_nhds h₁)).and
    ((hl.eventually (eventually_gt_nhds hs)).and (hnb.eventually h₂))

variable {F : ℝ × R4 × E → R4 × E}

def Tube (F : ℝ × R4 × E → R4 × E) (f : R4 × E → E) (U : R4) (z : R4 × E)
    (s : ℝ) : Prop :=
  F (0,z) = z ∧ ∀ t ∈ Icc 0 s,
    ContDiffAt ℝ 2 F (t,z) ∧ ContDiffAt ℝ 1 (field U f) (F (t,z)) ∧
      HasDerivAt (fun u => F (u,z)) (field U f (F (t,z))) t

theorem flow_tube {q : R4 × E} (h : Paths.Flow 2 (field U f) q F)
    (hf : ContDiffAt ℝ 2 f q) :
    ∀ᶠ z in 𝓝 ((0:ℝ),q), Tube F f U z.2 z.1 := by
  have hr : ContDiffAt ℝ 1 (field U f) q :=
    contDiffAt_const.prodMk (hf.of_le (by norm_num))
  have ht : Tendsto F (𝓝 ((0:ℝ),q)) (𝓝 q) := by simpa only [h.initial.self_of_nhds] using h.regular.continuousAt.tendsto
  have hreg : ContDiffAt ℝ 2 F (0,q) := by simpa using h.regular
  have hh := shrinking_segments ((hreg.eventually (by norm_num)).and
    ((ht.eventually (hr.eventually (by norm_num))).and h.deriv))
  exact ((continuousAt_snd (p := ((0:ℝ),q))).tendsto.eventually h.initial).and hh

theorem Tube.base {s : ℝ} {z : R4 × E} (h : Tube F f U z s) (hs : 0 ≤ s) :
    (F (s,z)).1 = line z.1 U s := by
  have he := ode_match (F := fun _ : R4 => U) (α := fun t => (F (t,z)).1) (β := line z.1 U)
    isPreconnected_Icc (left_mem_Icc.mpr hs)
    (by rw [h.1,line_zero]) (fun _ _ => contDiffAt_const)
    (fun t ht => ((ContinuousLinearMap.fst ℝ R4 E).hasFDerivAt.comp_hasDerivAt t
      (h.2 t ht).2.2).hasDerivWithinAt)
    (fun t _ => (line_deriv _ _ t).hasDerivWithinAt)
  exact he (right_mem_Icc.mpr hs)

end Vacuum.Global.Restart
