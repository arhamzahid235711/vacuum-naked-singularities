module

public import Vacuum.Analysis.LocalIntegral
public import Vacuum.Geometry.Curvature
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Limits of chart metrics and the Levi-Civita connection

The limiting metric is only C¹ on the box. Inverting the metric before
passing to the limit is justified on the compact image of its first jet.
This also handles the quadratic connection terms at the interface.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace Vacuum.Geometry

variable {ι : Type*} {l : Filter ι}

theorem compact_composition {X Y Z : Type*} [TopologicalSpace X] [UniformSpace Y]
    [UniformSpace Z] {K : Set X} {f : X → Y} {F : ι → X → Y}
    (hK : IsCompact K) (h : TendstoUniformlyOn F f l K)
    (hc : ContinuousOn f K) (φ : Y → Z) (hp : ∀ x ∈ K, ContinuousAt φ (f x)) :
    TendstoUniformlyOn (fun i x => φ (F i x)) (fun x => φ (f x)) l K := by
  intro u hu
  have hw : ∀ y ∈ f '' K, ContinuousAt φ y := by
    rintro _ ⟨x,hx,rfl⟩
    exact hp x hx
  have h' := (hK.image_of_continuousOn hc).uniformContinuousAt_of_continuousAt φ hw hu
  filter_upwards [h _ h'] with i hi
  exact fun x hx => hi x hx (mem_image_of_mem f hx)

namespace Lorentz

local instance : NormedAddCommGroup Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

/-- The first jet in a fixed chart. -/
def jet (g : Vec → Bilinear) (x : Vec) : Bilinear × Tri := (g x, fderiv ℝ g x)

/-- Koszul's formula applied to a first jet. -/
def christoffel (p : Bilinear × Tri) : Coeff :=
  let low := (1/2 : ℝ) • (p.2 + swapFirst p.2 - swapLast.comp (swapFirst p.2))
  (ContinuousLinearMap.compL ℝ Vec Covec Vec p.1.inverse).comp low

theorem christoffel_chart (M : Lorentz) (x : Vec) :
    christoffel (jet M.g x) = M.Γ x := rfl

theorem christoffel_at {p : Bilinear × Tri}
    (inv : ∃ e : Vec ≃L[ℝ] Covec, p.1 = e.toContinuousLinearMap)
    {a b : Bilinear × Tri → Vec} (ha : ContinuousAt a p) (hb : ContinuousAt b p) :
    ContinuousAt (fun q => christoffel q (a q) (b q)) p := by
  have hi : ContinuousAt (fun p : Bilinear × Tri => p.1.inverse) p := by
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := Prod.fst) (x := p) ?_ continuousAt_fst
    obtain ⟨e,he⟩ := inv
    rw [he]
    exact (contDiffAt_map_inverse (n := 1) e).continuousAt
  have hl : ContinuousAt (fun q : Bilinear × Tri =>
      (1/2 : ℝ) • (q.2 (a q) (b q) + q.2 (b q) (a q) -
        swapLast (swapFirst q.2 (a q)) (b q))) p := by
    have ht' : ContinuousAt (fun q : Bilinear × Tri => q.2) p := continuousAt_snd
    have hh : ContinuousAt (fun q : Bilinear × Tri => swapFirst q.2) p :=
      swapFirst.continuous.continuousAt.comp ht'
    have h₁ := (ContinuousAt.clm_apply (𝕜 := ℝ) (E := Vec) (F := Bilinear) ht' ha).clm_apply hb
    have h₂ := (ContinuousAt.clm_apply (𝕜 := ℝ) (E := Vec) (F := Bilinear) ht' hb).clm_apply ha
    have hv := ContinuousAt.clm_apply (𝕜 := ℝ) (E := Vec) (F := Bilinear) hh ha
    have h₃ := (swapLast.continuous.continuousAt.comp hv).clm_apply hb
    exact ((h₁.add h₂).sub h₃).const_smul (1/2 : ℝ)
  exact hi.clm_apply hl

/-- All limits are in a single crossing chart. The metric regularity drops
one order below the minimum required to form classical curvature. -/
structure MetricLimit (M : ι → Lorentz) (g : Vec → Bilinear)
    (l : Filter ι) (K : Set Vec) : Prop where
  compact : IsCompact K
  inside : ∀ᶠ i in l, K ⊆ (M i).domain
  regular : ∀ x ∈ K, ContDiffAt ℝ 1 g x
  signature : ∀ x ∈ K, ∃ E : Vec ≃L[ℝ] Vec, ∀ a b, g x (E a) (E b) = minkowski a b
  values : TendstoUniformlyOn (fun i => (M i).g) g l K
  first : TendstoUniformlyOn (fun i => fderiv ℝ (M i).g) (fderiv ℝ g) l K

namespace MetricLimit

variable {M : ι → Lorentz} {K : Set Vec} {g : Vec → Bilinear}

theorem invertible (H : MetricLimit M g l K) {x : Vec} (hx : x ∈ K) :
    ∃ e : Vec ≃L[ℝ] Covec, g x = e.toContinuousLinearMap := by
  obtain ⟨E,he⟩ := H.signature x hx
  refine ⟨(E.symm.trans minkowskiEquiv).trans
    (E.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)), ?_⟩
  ext u v
  change g x u v = minkowski (E.symm u) (E.symm v)
  rw [← he, E.apply_symm_apply, E.apply_symm_apply]

theorem jet_continuous (H : MetricLimit M g l K) : ContinuousOn (jet g) K := by
  intro x hx
  have h := H.regular x hx
  have hj : ContinuousAt (jet g) x := h.continuousAt.prodMk_nhds (h.continuousAt_fderiv one_ne_zero)
  exact hj.continuousWithinAt

theorem jets (H : MetricLimit M g l K) :
    TendstoUniformlyOn (fun i => jet (M i).g) (jet g) l K := by
  intro u hu
  exact (tendsto_id.prodMk tendsto_id).eventually ((H.values.prodMk H.first) u hu)

/-- Continuous observables of the first jet converge uniformly, in
particular when they include inverse metric coefficients. -/
theorem observable (H : MetricLimit M g l K) (φ : Bilinear × Tri → ℝ)
    (hφ : ∀ p : Bilinear × Tri, (∃ e : Vec ≃L[ℝ] Covec, p.1 = e.toContinuousLinearMap) →
      ContinuousAt φ p) :
    StrongL1 l (volume.restrict K) (fun i x => φ (jet (M i).g x)) (fun x => φ (jet g x)) := by
  have h0 (x) (hx : x ∈ K) := hφ (jet g x) (H.invertible hx)
  refine StrongL1.from_uniform H.compact ?_
    (fun x hx => (h0 x hx).comp_continuousWithinAt (H.jet_continuous x hx))
    (compact_composition H.compact H.jets H.jet_continuous φ h0)
  filter_upwards [H.inside] with i hi
  intro x hx
  have reg := (M i).regular x (hi hx)
  have ht : ContinuousAt (jet (M i).g) x :=
    reg.continuousAt.prodMk_nhds (reg.continuousAt_fderiv (by simp))
  exact ((hφ _ ((M i).g_equiv (hi hx))).comp ht).continuousWithinAt

theorem gamma (H : MetricLimit M g l K) (a b : Vec) (j : Fin 4) :
    StrongL1 l (volume.restrict K) (fun i x => (M i).Γ x a b j)
      (fun x => christoffel (jet g x) a b j) := by
  apply H.observable (fun p => christoffel p a b j)
  intro p inv
  exact (continuous_apply j).continuousAt.comp
    (christoffel_at inv (continuousAt_const (y := a)) (continuousAt_const (y := b)))

theorem quadratic (H : MetricLimit M g l K) (a b c : Vec) (j : Fin 4) :
    StrongL1 l (volume.restrict K) (fun i x => (M i).Γ x a ((M i).Γ x b c) j)
      (fun x => christoffel (jet g x) a (christoffel (jet g x) b c) j) := by
  apply H.observable (fun p => christoffel p a (christoffel p b c) j)
  intro p inv
  exact (continuous_apply j).continuousAt.comp
    (christoffel_at inv (continuousAt_const (y := a))
      (christoffel_at inv (continuousAt_const (y := b)) (continuousAt_const (y := c))))

end MetricLimit
end Lorentz
end Vacuum.Geometry
