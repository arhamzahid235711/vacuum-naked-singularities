module

public import Vacuum.Global.Geodesic
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Local existence of affine geodesics

Picard–Lindelöf is applied to the smooth physical spray. The time of
existence is uniform on a neighborhood of the initial phase point. The
resulting trajectories satisfy the physical equations in every chart.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

/-- Local solutions starting near x stay in an arbitrary specified open
patch for a common positive amount of time. -/
theorem local_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {U : Set E} (hF : ContDiffAt ℝ 1 F x) (hU : U ∈ 𝓝 x) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ y in 𝓝 x, ∃ f : ℝ → E, f 0 = y ∧
      ∀ t ∈ Icc (0 : ℝ) b, f t ∈ U ∧ HasDerivWithinAt f (F (f t)) (Icc 0 b) t := by
  obtain ⟨ε,hε,a,r,L,K,hr,hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF
  obtain ⟨f,hf,hc⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let V := closedBall x (r:ℝ)
  let I := Icc (0-ε) (0+ε)
  have hV : V ∈ 𝓝 x := closedBall_mem_nhds x hr
  have hI : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hVI : V ×ˢ I ∈ 𝓝 (x, (0 : ℝ)) := mem_nhds_prod_iff.mpr ⟨V,hV,I,hI,Subset.rfl⟩
  have hcont := hc.continuousAt hVI
  have hmem : U ∈ 𝓝 (f (x,0)) := by
    rw [show f (x,0) = x from (hf x (mem_of_mem_nhds hV)).1]
    exact hU
  obtain ⟨W,hW,T,hT,hsub⟩ :=
    mem_nhds_prod_iff.mp (inter_mem hVI (hcont.preimage_mem_nhds hmem))
  obtain ⟨b,hb,htb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  refine ⟨b,hb,?_⟩
  filter_upwards [hV,hW] with y hy hy'
  refine ⟨fun t => f (y,t), (hf y hy).1, ?_⟩
  have hp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) b) : (y,u) ∈ V ×ˢ I ∩ f ⁻¹' U := by
    have hu' : u ∈ closedBall (0 : ℝ) b := by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2
    exact hsub ⟨hy', htb hu'⟩
  intro t ht
  exact ⟨(hp t ht).2, ((hf y hy).2 t (hp t ht).1.2).mono (fun u hu => (hp u hu).1.2)⟩

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I) {S : Set ℝ} {f : ℝ → P} {i : I}

theorem spray_regular {z : R4 × R4} (hz : z ∈ (A.bundle i).target) :
    ContDiffAt ℝ 1 (A.spray i) z := by
  rw [A.target] at hz
  have hΓ := ((A.regular i z.1 hz.1).2.comp z contDiffAt_fst)
  exact contDiffAt_snd.prodMk ((hΓ.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

/-- A phase trajectory in one chart satisfies the coordinate equations
in every overlapping chart by the differentiated metric identity. -/
theorem geodesic_of_phase (hc : ContinuousOn f S)
    (hs : ∀ t ∈ S, f t ∈ (A.bundle i).source)
    (hd : ∀ t ∈ S, HasDerivWithinAt (A.bundle i ∘ f)
      (A.spray i (A.bundle i (f t))) S t) :
    A.Geodesic S f := by
  let z j := A.base j ∘ A.π ∘ f
  let v j (u : ℝ) := (A.bundle j (f u)).2
  have both (j : I) (t : ℝ) (ht : t ∈ S) (hj : f t ∈ (A.bundle j).source) :
      HasDerivWithinAt (z j) (v j t) S t ∧
        HasDerivWithinAt (v j) ((A.data j).acceleration (z j t) (v j t)) S t := by
    have hphase := hd t ht
    have hx := (A.source i _).mp (hs t ht)
    have hy := (A.source j _).mp hj
    have hpos : HasDerivWithinAt (z i) (v i t) S t := by
      have hp := (ContinuousLinearMap.fst ℝ R4 R4).hasFDerivAt.comp_hasDerivWithinAt t hphase
      exact hp.congr (fun u hu => (A.fst i _ (hs u hu)).symm) (A.fst i _ (hs t ht)).symm
    have hvel : HasDerivWithinAt (v i) ((A.data i).acceleration (z i t) (v i t)) S t := by
      have hp := (ContinuousLinearMap.snd ℝ R4 R4).hasFDerivAt.comp_hasDerivWithinAt t hphase
      unfold spray at hp
      rw [A.fst i _ (hs t ht)] at hp
      exact hp
    let ψ := A.base j ∘ (A.base i).symm
    have heval (u : ℝ) (hu : u ∈ S) : ψ (z i u) = z j u := by
      unfold ψ z
      simp only [Function.comp_apply, (A.base i).left_inv ((A.source i _).mp (hs u hu))]
    have hdv (u : ℝ) (hu : u ∈ S) (huj : f u ∈ (A.bundle j).source) :
        v j u = fderiv ℝ ψ (z i u) (v i u) := A.velocity i j _ (hs u hu) huj
    obtain ⟨hp,hv⟩ := (A.change i j _ hx hy).geodesic (z := z i) (v := v i) rfl hpos hvel
    rw [hdv t ht hj, ← heval t ht]
    refine ⟨hp.congr (fun u hu => (heval u hu).symm) (heval t ht).symm,
      hv.congr_of_eventuallyEq_of_mem ?_ ht⟩
    filter_upwards [(hc t ht).preimage_mem_nhdsWithin ((A.bundle j).open_source.mem_nhds hj),
      eventually_mem_nhdsWithin] with u hu hu'
    exact hdv u hu' hu
  exact ⟨hc, fun j t ht hj => (both j t ht hj).1, fun j t ht hj => (both j t ht hj).2⟩

theorem geodesic_of_coordinates {α : ℝ → R4 × R4}
    (h : ∀ t ∈ S, α t ∈ (A.bundle i).target ∧
      HasDerivWithinAt α (A.spray i (α t)) S t) :
    A.Geodesic S ((A.bundle i).symm ∘ α) := by
  have hc : ContinuousOn α S := fun t ht => (h t ht).2.continuousWithinAt
  apply A.geodesic_of_phase (i := i)
    ((A.bundle i).symm.continuousOn.comp hc (fun t ht => (h t ht).1))
    (fun t ht => (A.bundle i).map_target (h t ht).1)
  intro t ht
  have he (u : ℝ) (hu : u ∈ S) := (A.bundle i).right_inv (h u hu).1
  rw [Function.comp_apply, he t ht]
  exact (h t ht).2.congr he (he t ht)

/-- A solution on the entire compact parameter interval, including its
terminal phase point. -/
def Admits (p : P) (b : ℝ) := ∃ f, f 0 = p ∧ A.Geodesic (Icc 0 b) f

/-- The same positive duration is attained by every nearby initial tangent. -/
theorem local_time (p : P) : ∃ b > 0, ∀ᶠ q in 𝓝 p, A.Admits q b := by
  obtain ⟨i,hi⟩ := A.bundle_cover p
  have hz := (A.bundle i).map_source hi
  obtain ⟨b,hb,hsol⟩ := local_ode (A.spray_regular hz) ((A.bundle i).open_target.mem_nhds hz)
  refine ⟨b,hb,?_⟩
  filter_upwards [(A.bundle i).open_source.mem_nhds hi,
    ((A.bundle i).continuousAt hi).tendsto.eventually hsol] with q hq hα
  obtain ⟨α,h₀,h⟩ := hα
  exact ⟨_, by rw [Function.comp_apply, h₀, (A.bundle i).left_inv hq],
    A.geodesic_of_coordinates h⟩

theorem positive_time (p : P) : ∃ b > 0, A.Admits p b := by
  obtain ⟨b,hb,hs⟩ := A.local_time p
  exact ⟨b,hb,hs.self_of_nhds⟩

end PhysicalAtlas
end Vacuum.Global
