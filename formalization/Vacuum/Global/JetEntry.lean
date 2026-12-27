module

public import Vacuum.Global.NullJet

/-!
# Isometric first jets starting at an attached point

The two first jets need only have the same limit from positive time.
The ODE holds in the interior. The Grönwall estimate is applied from
an interior time a and then a tends to zero.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace Vacuum.Global.IsometryJet

theorem same_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {s : ℝ → Set E} {v : ℝ → E → E} {K : ℝ≥0} {p : E}
    (hv : ∀ t, LipschitzOnWith K (v t) (s t))
    (hf : Tendsto f (𝓝[>] 0) (𝓝 p)) (hg : Tendsto g (𝓝[>] 0) (𝓝 p))
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f (v t (f t)) t ∧ f t ∈ s t ∧
      HasDerivAt g (v t (g t)) t ∧ g t ∈ s t) : f =ᶠ[𝓝[>] 0] g := by
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  filter_upwards [Ioc_mem_nhdsGT hb] with t ht
  have h₀ : Tendsto (fun a => dist (f a) (g a) * Real.exp (K*(t-a))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a => Real.exp (K*(t-a))) := by fun_prop
    simpa only [dist_self,zero_mul] using (hf.dist hg).mul
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply ge_of_tendsto h₀
  filter_upwards [Ioc_mem_nhdsGT ht.1] with a ha
  have hm : Icc a t ⊆ Ioc 0 b := fun _ hr => ⟨ha.1.trans_le hr.1,hr.2.trans ht.2⟩
  exact dist_le_of_trajectories_ODE_of_mem (f := f) (g := g)
    (a := a) (b := t) (fun r _ => hv r)
    (fun _ hr => (hs (hm hr)).1.continuousAt.continuousWithinAt)
    (fun _ hr => (hs (hm (Ico_subset_Icc_self hr))).1.hasDerivWithinAt)
    (fun _ hr => (hs (hm (Ico_subset_Icc_self hr))).2.1)
    (fun _ hr => (hs (hm hr)).2.2.1.continuousAt.continuousWithinAt)
    (fun _ hr => (hs (hm (Ico_subset_Icc_self hr))).2.2.1.hasDerivWithinAt)
    (fun _ hr => (hs (hm (Ico_subset_Icc_self hr))).2.2.2)
    le_rfl t (right_mem_Icc.mpr ha.2)

theorem from_boundary {A D : CoordinateData} {G : R4 → Symbol4} {p : First}
    {σ u : ℝ → R4} {a : Params} {f g : R4 → R4}
    (hG : ContDiffAt ℝ 1 G p.1)
    (ha : Tendsto (fun t => (A.Γ (σ t),u t)) (𝓝[>] 0) (𝓝 a))
    (hf : Tendsto (first f ∘ σ) (𝓝[>] 0) (𝓝 p))
    (hg : Tendsto (first g ∘ σ) (𝓝[>] 0) (𝓝 p))
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt σ (u t) t ∧
      IsometryJet A D f (σ t) ∧ D.Γ (f (σ t)) = G (f (σ t)) ∧
      IsometryJet A D g (σ t) ∧ D.Γ (g (σ t)) = G (g (σ t))) :
    first f ∘ σ =ᶠ[𝓝[>] 0] first g ∘ σ := by
  let D' : CoordinateData := { D with Γ := G }
  obtain ⟨K,V,hV,hK⟩ := (field_regular (D := D') (p := (a,p)) hG).exists_lipschitzOnWith
  let α (t : ℝ) := (A.Γ (σ t),u t)
  let S (t : ℝ) := {z | (α t,z) ∈ V}
  let v (t : ℝ) (z : First) := field D' (α t,z)
  have hl (t : ℝ) : LipschitzOnWith K (v t) (S t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have he := hK.dist_le_mul (α t,y) hy (α t,z) hz
    rw [Prod.dist_eq (x := (α t,y)) (y := (α t,z))] at he
    simpa [v] using he
  apply same_limit hl hf hg
  filter_upwards [h,(ha.prodMk_nhds hf) hV,(ha.prodMk_nhds hg) hV] with t ht h₁ h₂
  obtain ⟨ht,hf',he,hg',he'⟩ := ht
  have hf₁ := hf'.first_velocity ht
  have hg₁ := hg'.first_velocity ht
  simp only [field,first,he,he'] at hf₁ hg₁
  exact ⟨hf₁,h₁,hg₁,h₂⟩

end Vacuum.Global.IsometryJet
