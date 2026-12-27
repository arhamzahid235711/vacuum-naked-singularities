module

public import Vacuum.Global.MarkedCone

/-!
# Affine lengths in a C¹ ambient spacetime

This formulation uses base curves and ordinary derivatives on open
time intervals. The right-hand limit of position and velocity fixes the
actual affine scale at a marked point. No uniqueness or differentiability
of the Christoffel symbols is built into the definition.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal
namespace Vacuum.Global

theorem IsometryJet.phase {D H : CoordinateData} {Φ : R4 → R4}
    {z v : ℝ → R4} {t : ℝ} (h : IsometryJet D H Φ (z t))
    (hz : HasDerivAt z (v t) t) (hv : HasDerivAt v (D.acceleration (z t) (v t)) t) :
    HasDerivAt (Φ ∘ z) (fderiv ℝ Φ (z t) (v t)) t ∧
    HasDerivAt (fun s => fderiv ℝ Φ (z s) (v s))
      (H.acceleration (Φ (z t)) (fderiv ℝ Φ (z t) (v t))) t := by
  obtain ⟨h₁,h₂⟩ := h.geodesic (S := univ) (z := z) (v := v) rfl
    hz.hasDerivWithinAt hv.hasDerivWithinAt
  exact ⟨h₁.hasDerivAt univ_mem,h₂.hasDerivAt univ_mem⟩

namespace Ambient
variable {Y J : Type*} [TopologicalSpace Y] (N : Ambient Y J)

def phase (i : J) (f : ℝ → Y) (t : ℝ) : R4 × R4 :=
  (N.base i (f t),deriv (N.base i ∘ f) t)

/-- The affine geodesic equation on an open time domain. -/
structure OpenGeodesic (S : Set ℝ) (f : ℝ → Y) : Prop where
  cont : ∀ t ∈ S, ContinuousAt f t
  diff : ∀ i t, t ∈ S → f t ∈ (N.base i).source → DifferentiableAt ℝ (N.base i ∘ f) t
  vel : ∀ i t, t ∈ S → f t ∈ (N.base i).source →
    HasDerivAt (deriv (N.base i ∘ f))
      ((N.data i).acceleration (N.base i (f t)) (deriv (N.base i ∘ f) t)) t

def Starts (i : J) (q : R4 × R4) (f : ℝ → Y) : Prop :=
  (∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ (N.base i).source) ∧
    Tendsto (N.phase i f) (𝓝[>] 0) (𝓝 q)

def Reaches (i : J) (q : R4 × R4) (b : ℝ) : Prop :=
  0 < b ∧ ∃ f, N.Starts i q f ∧ N.OpenGeodesic (Ioo 0 b) f

def length (i : J) (q : R4 × R4) : ℝ≥0∞ :=
  ⨆ b : ℝ, ⨆ _ : N.Reaches i q b, ENNReal.ofReal b

variable {N} {f : ℝ → Y} {S : Set ℝ} {t b : ℝ} {i : J} {q : R4 × R4}

theorem Reaches.le_length (h : N.Reaches i q b) : ENNReal.ofReal b ≤ N.length i q :=
  le_iSup_of_le b (le_iSup_of_le h le_rfl)

theorem length_le {c : ℝ} (h : ∀ a, N.Reaches i q a → a ≤ c) :
    N.length i q ≤ ENNReal.ofReal c :=
  iSup_le fun a => iSup_le fun ha => ENNReal.ofReal_le_ofReal (h a ha)

theorem OpenGeodesic.phase_deriv (h : N.OpenGeodesic S f) (ht : t ∈ S)
    (hi : f t ∈ (N.base i).source) :
    HasDerivAt (N.phase i f) ((N.data i).spray (N.phase i f t)) t :=
  (h.diff _ _ ht hi).hasDerivAt.prodMk (h.vel _ _ ht hi)

/-- In a classical overlap control of one chart suffices. The C¹ metric
of the ambient space supplies the transition identities everywhere. -/
theorem of_coordinates {z v : ℝ → R4} (hs : IsOpen S)
    (he : ∀ t ∈ S, z t ∈ (N.base i).target)
    (hz : ∀ t ∈ S, HasDerivAt z (v t) t)
    (hv : ∀ t ∈ S, HasDerivAt v ((N.data i).acceleration (z t) (v t)) t) :
    N.OpenGeodesic S ((N.base i).symm ∘ z) := by
  let g := (N.base i).symm ∘ z
  have hc (t : ℝ) (ht : t ∈ S) : ContinuousAt g t :=
    ((N.base i).symm.continuousAt (he _ ht)).comp (hz _ ht).continuousAt
  have hcj (j : J) (t : ℝ) (ht : t ∈ S) (hj : g t ∈ (N.base j).source) :
      IsometryJet (N.data i) (N.data j) (N.base j ∘ (N.base i).symm) (z t) := by
    have h := N.change i j _ ((N.base i).map_target (he t ht)) hj
    rw [(N.base i).right_inv (he _ ht)] at h
    exact h
  have hder (j : J) (t : ℝ) (ht : t ∈ S) (hj : g t ∈ (N.base j).source) :=
    (hcj j t ht hj).phase (v := v) (hz _ ht) (hv _ ht)
  refine ⟨hc,fun j t ht hj => (hder j t ht hj).1.differentiableAt,?_⟩
  intro j t ht hj
  rw [← Function.comp_assoc,(hder j t ht hj).1.deriv]
  apply (hder j t ht hj).2.congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds ht,(hc _ ht).preimage_mem_nhds
    ((N.base j).open_source.mem_nhds hj)] with u hu hu'
  exact (hder j u hu hu').1.deriv

theorem lift_phase {z v : ℝ → R4} (hs : IsOpen S)
    (he : ∀ t ∈ S, z t ∈ (N.base i).target)
    (hz : ∀ t ∈ S, HasDerivAt z (v t) t) (ht : t ∈ S) :
    N.phase i ((N.base i).symm ∘ z) t = (z t,v t) := by
  have hd : HasDerivAt (N.base i ∘ (N.base i).symm ∘ z) (v t) t := by
    apply (hz _ ht).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds ht] with u hu
    exact (N.base i).right_inv (he _ hu)
  exact Prod.ext ((N.base i).right_inv (he _ ht)) hd.deriv

end Ambient

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {A : PhysicalAtlas X P I} {f : ℝ → P} {S : Set ℝ} {t : ℝ} {i : I}

theorem Geodesic.open_phase (h : A.Geodesic S f) (hs : IsOpen S)
    (ht : t ∈ S) (hi : f t ∈ (A.bundle i).source) :
    A.ambient.phase i (A.π ∘ f) t = A.bundle i (f t) :=
  Prod.ext (A.fst i _ hi).symm ((h.position i t ht hi).hasDerivAt (hs.mem_nhds ht)).deriv

theorem Geodesic.project (h : A.Geodesic S f) (hs : IsOpen S) :
    A.ambient.OpenGeodesic S (A.π ∘ f) := by
  have hc (t : ℝ) (ht : t ∈ S) := h.cont.continuousAt (hs.mem_nhds ht)
  have he (i : I) (t : ℝ) (ht : t ∈ S) (hi : A.π (f t) ∈ (A.base i).source) :
      HasDerivAt (A.ambient.base i ∘ A.π ∘ f) (A.bundle i (f t)).2 t :=
    (h.position i _ ht ((A.source i _).mpr hi)).hasDerivAt (hs.mem_nhds ht)
  refine ⟨fun t ht => A.continuous_projection.continuousAt.comp (hc t ht),
    fun i t ht hi => (he i t ht hi).differentiableAt,?_⟩
  intro i t ht hi
  have hsi := (A.source i (f t)).mpr hi
  rw [(he i t ht hi).deriv]
  apply ((h.velocity i t ht hsi).hasDerivAt (hs.mem_nhds ht)).congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds ht,(hc _ ht).preimage_mem_nhds
    ((A.bundle i).open_source.mem_nhds hsi)] with u hu hu'
  exact (he i u hu ((A.source i _).mp hu')).deriv

end PhysicalAtlas
end Vacuum.Global
