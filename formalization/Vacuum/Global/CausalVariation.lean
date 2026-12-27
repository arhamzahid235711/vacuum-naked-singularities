module

public import Vacuum.Global.MetricCrossing

/-!
# Local radial geodesics with future nonspacelike initial vectors

A nonconstant radial solution never stops, by uniqueness for the
geodesic spray from every intermediate time. Consequently a nonpositive
pairing with the time orientation at the start suffices.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry Variation

namespace CoordinateData.Fan.Tube
variable {D : CoordinateData} {p q x : Vec} {G : D.Fan p} {M : Lorentz}

theorem velocity_ne (h : G.Tube M q x) (hne : x ≠ q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    G.velocities q (t,x) ≠ 0 := by
  intro hz
  let u (s : ℝ) := G.flow (s,x,G.aim q x)
  let a := (u t).1
  have he : u t = (a,0) := Prod.ext rfl hz
  have h₀ : D.spray (a,0) = 0 := by ext <;> simp [spray,acceleration]
  have hs : Icc (0:ℝ) 1 ⊆ Ioo (-2:ℝ) 2 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hk : EqOn u (fun _ => (a,(0:Vec))) (Icc (0:ℝ) 1) :=
    ode_match (F := D.spray) isPreconnected_Icc ht he
      (fun s hs' => spray_regular (h.ray.symbol s (hs hs')) _)
      (fun s hs' => (h.ray.deriv s (hs hs')).hasDerivWithinAt)
      (fun s _ => by rw [h₀]; exact (hasDerivAt_const _ _).hasDerivWithinAt)
  have h₁ : u 0 = u 1 := (hk (left_mem_Icc.mpr zero_le_one)).trans
    (hk (right_mem_Icc.mpr zero_le_one)).symm
  exact hne ((congrArg Prod.fst h.ray.initial).symm.trans
    ((congrArg Prod.fst h₁).trans h.terminal))

end CoordinateData.Fan.Tube

namespace Variation.Fixed
variable {M : Lorentz} {σ K : Param → Vec} {T v : Vec → Vec} {q x : Vec}

theorem causal (h : Fixed M σ K v q x) (ho : Oriented M T)
    (hn : M.g x (v x) (v x) ≤ 0) (ht : M.g x (T x) (v x) ≤ 0)
    (hne : ∀ t ∈ Icc (0:ℝ) 1, K (t,x) ≠ 0) (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) :
    FutureNull (M.g (σ (t,x))) (T (σ (t,x))) (K (t,x)) ∨
      FutureTimelike (M.g (σ (t,x))) (T (σ (t,x))) (K (t,x)) := by
  have hq (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      M.g (σ (s,x)) (K (s,x)) (K (s,x)) ≤ 0 := by
    have he := h.constant hs
    simp only [speed,Lorentz.pair,separation,neg_neg] at he
    exact he.trans_le hn
  let b (s : ℝ) := M.g (σ (s,x)) (T (σ (s,x))) (K (s,x))
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : b s ≠ 0 := by
    have hi := (h.along s hs).inside
    have hu := ho.time _ hi
    rcases (hq s hs).eq_or_lt with he|hl
    · exact (lorentz_signature M hi).null_pair_ne hu he (hne s hs)
    exact (lorentz_signature M hi).time_pair_ne hu hl
  have hc : ContinuousOn b (Icc 0 1) := by
    intro s hs
    have hh := h.along s hs
    have hz : ContinuousAt (fun u => σ (u,x)) s := (time_derivative hh.diff).continuousAt
    have hk : ContinuousAt (fun u => K (u,x)) s := (time_derivative hh.vel).continuousAt
    have hg := (M.g_diff hh.inside).continuousAt.comp (f := fun u => σ (u,x)) hz
    have ht := (ho.cont.continuousAt (M.isOpen.mem_nhds hh.inside)).comp (f := fun u => σ (u,x)) hz
    exact ((hg.clm_apply ht).clm_apply hk).continuousWithinAt
  have h₀ : b 0 ≤ 0 := by simpa only [b,h.start,h.initial] using ht
  have hs : b t < 0 := by
    by_contra! hh
    have hs : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht'.2
    obtain ⟨s,hst,he⟩ := intermediate_value_Icc ht'.1 (hc.mono hs)
      (show (0:ℝ) ∈ Icc (b 0) (b t) from ⟨h₀,hh⟩)
    exact hb s (hs hst) he
  exact (hq t ht').eq_or_lt.imp (fun he => ⟨he,hs⟩) (fun hl => ⟨hl,hs⟩)

end Variation.Fixed

namespace Ambient
variable {X I : Type*} [TopologicalSpace X] {A : Ambient X I} {i : I}
  {x p q : Vec} {G : (A.data i).Fan p}

theorem SymbolsC1.causal_link (h : A.SymbolsC1)
    (hu : ∀ᶠ y in 𝓝 x, G.Tube (h.chart i) q y)
    (hn : (A.data i).g x (G.aim q x) (G.aim q x) ≤ 0)
    (ht : (A.data i).g x ((A.data i).T x) (G.aim q x) ≤ 0) :
    A.Link ((A.base i).symm x) ((A.base i).symm q) := by
  by_cases hne : x = q
  · rw [hne]; exact .refl _
  have hΓ : ∀ z ∈ (h.chart i).domain, (h.chart i).Γ z = (A.data i).Γ z :=
    fun _ hz => h.coefficients hz
  have hf := CoordinateData.Fan.fixed hΓ hu
  let e := A.base i
  let z := G.points q ∘ atPoint x
  let γ := e.symm ∘ z
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : A.CausalAt γ s := by
    have ha := hf.along s hs
    have hi : z s ∈ e.target := ha.inside
    have hz : ContDiffAt ℝ 1 z s :=
      (ha.smooth.of_le (by norm_num)).comp (f := atPoint x) s
        (contDiffAt_id.prodMk contDiffAt_const)
    have he : e ∘ γ =ᶠ[𝓝 s] z := by
      filter_upwards [hz.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hi)] with u hu
      exact e.right_inv hu
    have hdz : HasDerivAt z (G.velocities q (s,x)) s := by
      have hh := time_derivative ha.diff
      rwa [ha.deriv.self_of_nhds] at hh
    refine ⟨(e.symm.continuousAt hi).comp hz.continuousAt,i,_,e.map_target hi,
      hz.congr_of_eventuallyEq he,hdz.congr_of_eventuallyEq he,?_⟩
    change (A.data i).null ((e ∘ γ) s) _ ∨ (A.data i).timelike ((e ∘ γ) s) _
    rw [he.self_of_nhds]
    exact hf.causal (h.oriented i) hn ht (fun _ hh => hu.self_of_nhds.velocity_ne hne hh) s hs
  have he := Link.segment zero_le_one hd
  have h₀ : γ 0 = e.symm x := congrArg e.symm hf.start
  have h₁ : γ 1 = e.symm q := congrArg e.symm hf.finish
  rwa [h₀,h₁] at he

end Ambient
end Vacuum.Global
