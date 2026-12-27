module

public import Vacuum.Cap.FringeModulus

/-!
# Recovering trace convergence at a cut edge

There is no additional subsequence. A marked point in the open
angular and temporal part of the front controls a point on the edge
by the relative modulus. The same estimate gives convergence along
moving points of the full closed shell tending to the front.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Fringe

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

variable {f : ℕ → Vec → ℝ} {x : Vec} {y : ℕ → Vec}

theorem Relative.subseq (h : Relative f) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Relative (f ∘ σ) := by
  obtain ⟨C,hC,hf⟩ := h
  exact ⟨C,hC,hσ.tendsto_atTop.eventually hf⟩

theorem Relative.cauchy (h : Relative f)
    (hi : ∀ z ∈ Base.center, z 0 = 0 → CauchySeq (fun j => f j z))
    (hx : x ∈ working) (hu : x 0 = 0) : CauchySeq (fun j => f j x) := by
  obtain ⟨C,_,hf⟩ := h
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have ht : Tendsto (fun t => C*(dist x (Base.ray x t))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=x) |>.dist (Base.approaching x)).const_mul C
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,he⟩ := (hp.and
    (ht.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  obtain ⟨hz,hr⟩ := Base.open_face hx hu ht
  have hh : ∀ᶠ j in atTop, dist (f j x) (f j (Base.ray x t)) < ε/3 := by
    filter_upwards [hf] with j hj
    have ha := hj _ hx hu _ (Base.center_mem hz hr)
    rw [hr,Real.sqrt_zero,add_zero] at ha
    exact ha.trans_lt he
  obtain ⟨K,hK⟩ := eventually_atTop.mp hh
  obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp (hi _ hz hr) (ε/3) (by positivity)
  refine ⟨max K L,?_⟩
  intro m hm n hn
  refine lt_of_le_of_lt (dist_triangle4 (f m x) (f m (Base.ray x t))
    (f n (Base.ray x t)) (f n x)) ?_
  have hm' := hK m (le_of_max_le_left hm)
  have hn' := hK n (le_of_max_le_left hn)
  have h' := hL m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  rw [dist_comm (f n (Base.ray x t))]
  linarith only [hm',hn',h']

theorem Relative.moving (h : Relative f) (hx : x ∈ working) (hu : x 0 = 0)
    (ht : CauchySeq (fun j => f j x)) (hy : Tendsto y atTop (𝓝 x))
    (he : ∀ᶠ j in atTop, y j ∈ working) :
    Tendsto (fun j => f j (y j)) atTop (𝓝 (limUnder atTop (fun j => f j x))) := by
  obtain ⟨C,_,hf⟩ := h
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete ht
  rw [hc.limUnder_eq]
  have hz : Tendsto (fun j => C*(dist x (y j) + Real.sqrt (y j 0))) atTop (𝓝 0) := by
    simpa [hu] using (((tendsto_const_nhds (x:=x)).dist hy).add
      (tendsto_pi_nhds.mp hy 0).sqrt).const_mul C
  have hh := tendsto_iff_dist_tendsto_zero.mp hc
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (show Tendsto (fun j => C * (dist x (y j) + Real.sqrt (y j 0)) + dist (f j x) c)
      atTop (𝓝 0) by simpa using hz.add hh)
  filter_upwards [hf,he] with j hj hj'
  have hp := hj x hx hu _ hj'
  rw [dist_comm] at hp
  exact (dist_triangle (f j (y j)) (f j x) c).trans (add_le_add hp le_rfl)

theorem Relative.continuous (h : Relative f) (hx : x ∈ working) (hu : x 0 = 0)
    (ht : ∀ z ∈ working, CauchySeq (fun j => f j z)) :
    ContinuousWithinAt (fun z => limUnder atTop (fun j => f j z)) working x := by
  obtain ⟨C,_,hf⟩ := h
  have hp (z : Vec) (hz : z ∈ working) :
      Tendsto (fun j => f j z) atTop (𝓝 (limUnder atTop (fun j => f j z))) := by
    obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete (ht z hz)
    rwa [hc.limUnder_eq]
  have hy := tendsto_id.mono_left (nhdsWithin_le_nhds (a:=x) (s:=working))
  have hz : Tendsto (fun z : Vec => C*(dist x z + Real.sqrt (z 0))) (𝓝[working] x) (𝓝 0) := by
    simpa [hu] using (((tendsto_const_nhds (x:=x)).dist hy).add
      (tendsto_pi_nhds.mp hy 0).sqrt).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hz
  filter_upwards [self_mem_nhdsWithin] with z h
  rw [dist_comm]
  exact le_of_tendsto ((hp x hx).dist (hp z h)) (hf.mono fun _ hj => hj _ hx hu _ h)

end Vacuum.Cap.Fringe
