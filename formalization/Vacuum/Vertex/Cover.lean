module

public import Vacuum.Vertex.Slab

/-!
# From the regular pieces to the two ends of the crossing interval

A single marked profile is compared throughout. The coordinate charts
may differ on the three regular patches. Agreement is required only
within each spacetime and in the fixed marking.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Flow.Optical
open Geometry
open Band (Profile)

variable {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b₀ : X → Fin 2 → X} {g : Vec → Bilinear} {G : ι → Vec → Bilinear}
    {p : ℝ × X → Vec} {P : ι → ℝ × X → Vec} {z : ℝ × X} {D T : Set (ℝ × X)}
    {K : Set X} {A : Set Vec} {n : ℕ}
open Band
open Vacuum.Optical (Ray compact affine compact_affine compact_mem affine_pos)
variable {r R t α β : ℝ} {f : ℝ × X → Profile} {F : ι → ℝ × X → Profile}
open Splice

structure Launch (l : Filter ι) (K : Set X) (R : ℝ) (b₀ : X → Fin 2 → X)
    (F : ι → ℝ × X → Profile) (f : ℝ × X → Profile) where
  P : ι → ℝ × X → Vec
  p : ℝ × X → Vec
  A : Set Vec
  D : Set (ℝ × X)
  G : ι → Vec → Bilinear
  g : Vec → Bilinear
  ha : IsCompact A
  hd : IsCompact D
  star : Star D
  margin : Icc (0:ℝ) R ×ˢ K ⊆ interior D
  param : Data l D 4 P p
  maps : MapsTo p (Icc (0:ℝ) R ×ˢ K) (interior A)
  metric : Data l A 2 G g
  det : ∀ z ∈ Icc (0:ℝ) R ×ˢ K, 0 < (smallCut g b₀ p z).det
  ref : LaunchSection K R g b₀ p f
  app : ∀ᶠ i in l, LaunchSection K R (G i) b₀ (P i) (F i)

theorem Launch.data (h : Launch l K R b₀ F f) (hk : IsCompact K)
    (hK : K ⊆ closure (interior K)) (hb : ∀ x ∈ K, ContDiffAt ℝ 2 b₀ x) (hp : 0 < R) :
    Data l (startBand K R) 2 F f :=
  start_data hk hK h.hd h.star hp h.margin h.ha h.maps h.metric h.param hb h.det h.ref h.app


structure Ends (l : Filter ι) (K : Set X) (α β : ℝ) (b₀ : X → Fin 2 → X)
    (F : ι → ℝ × X → Profile) (f : ℝ × X → Profile) where
  t : ℝ
  r : ℝ
  R : ℝ
  positive : 0 < t
  early : t < α
  late : β < R
  free : r < R
  initial : Launch l K t b₀ F f
  first : Slab l K t α b₀ F f
  last : Slab l K β (2*R) b₀ F f
  ref : EndSection K r R f
  app : ∀ᶠ i in l, EndSection K r R (F i)

theorem Ends.data (h : Ends l K α β b₀ F f) (hk : IsCompact K)
    (hK : K ⊆ closure (interior K)) (hb : ∀ x ∈ K, ContDiffAt ℝ 2 b₀ x) (hw : α < β) :
    Data l (ends K α β) 2 F f := by
  have hβ := (h.positive.trans h.early).trans hw
  have hR := hβ.trans h.late
  have hD : h.R < 2*h.R := by linarith
  have hc := compact_strict hβ h.late
  have hd := compact_strict hR hD
  have h₀ := h.initial.data hk hK hb h.positive
  have h₁ := h.first.data hk hb h.positive h.early
  have h₂ := h.last.data hk hb hβ (h.late.trans hD)
  have he : Cuts l K h.R F f :=
    sampled_cuts h₂ (isCompact_Icc.prod hk) hk fun _ hx => ⟨⟨hc.le,hd.le⟩,hx⟩
  have hf : Cuts l K (2*h.R) F f :=
    sampled_cuts h₂ (isCompact_Icc.prod hk) hk fun _ hx => ⟨⟨(hc.trans hd).le,le_rfl⟩,hx⟩
  have h₃ := tail_data hk hK h.free hR he hf h.ref h.app
  have closed (a b : ℝ) : IsClosed (Icc a b ×ˢ K) := isClosed_Icc.prod hk.isClosed
  have ha := h₀.unite h₁ (closed _ _) (closed _ _)
  have hz := h₂.unite h₃ (closed _ _) (closed _ _)
  apply (ha.unite hz ((closed _ _).union (closed _ _)) ((closed _ _).union (closed _ _))).mono
  rintro z ⟨hu,hx⟩
  rcases hu with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · left
    rcases le_total z.1 (compact h.t) with h | h
    · exact Or.inl ⟨⟨hl,h⟩,hx⟩
    · exact Or.inr ⟨⟨h,hr⟩,hx⟩
  · right
    rcases le_total z.1 (compact h.R) with h | h
    · exact Or.inl ⟨⟨hl,h.trans hd.le⟩,hx⟩
    · exact Or.inr ⟨⟨h,hr⟩,hx⟩

end Vacuum.Flow.Optical
