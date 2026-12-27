module

public import Vacuum.Vertex.FiniteSamples
public import Vacuum.Vertex.Launch

/-!
# The compactified regular segment

Only strictly positive, finite affine radii are used to identify the
spacetime cut. At the vertex, the value and the two ambient derivatives
are forced by the smooth extension of the marked data.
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

def startBand (K : Set X) (R : ℝ) := Icc (0:ℝ) (compact R) ×ˢ K

def radius (z : ℝ × X) := (Vacuum.Optical.affine z.1,z.2)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem radius_in (hp : 0 < R) :
    MapsTo radius (startBand K R) (Icc (0:ℝ) R ×ˢ K) := by
  intro z hz
  have ht := hz.1.2.trans_lt (compact_mem hp).2
  have hu := (le_div_iff₀ (by positivity : 0 < 1+R)).mp hz.1.2
  refine ⟨⟨div_nonneg hz.1.1 (sub_pos.mpr ht).le,
    (div_le_iff₀ (sub_pos.mpr ht)).mpr ?_⟩,hz.2⟩
  nlinarith

theorem radius_reg (hp : 0 < R) (hz : z ∈ startBand K R) : ContDiffAt ℝ 2 radius z :=
  (contDiffAt_fst.div (contDiffAt_const.sub contDiffAt_fst)
    (sub_pos.mpr (hz.1.2.trans_lt (compact_mem hp).2)).ne').prodMk contDiffAt_snd


structure LaunchSection (K : Set X) (R : ℝ) (g : Vec → Bilinear) (b₀ : X → Fin 2 → X)
    (p : ℝ × X → Vec) (f : ℝ × X → Profile) : Prop where
  central : Central (Icc (0:ℝ) R ×ˢ K) p
  smooth : ∀ z ∈ startBand K R, ContDiffAt ℝ 2 f z
  metric : ∀ z ∈ startBand K R, 0 < z.1 →
    f z = normalize (cutOf g b₀ p (radius z),(radius z).1)

theorem LaunchSection.values (h : LaunchSection K R g b₀ p f) (hp : 0 < R)
    (he : Actual (Icc (0:ℝ) R ×ˢ K) g b₀ p) :
    EqOn (vertexCut g b₀ p ∘ radius) f (interior (startBand K R)) := by
  intro z hz
  have hz' := interior_subset hz
  rw [startBand,interior_prod_eq,interior_Icc] at hz
  have ht : 0 < (radius z).1 := affine_pos
    ⟨hz.1.1,hz.1.2.trans (compact_mem hp).2⟩
  exact (he _ (radius_in hp hz') ht).trans (h.metric z hz' hz.1.1).symm

theorem start_data (hk : IsCompact K) (hK : K ⊆ closure (interior K))
    (hd : IsCompact D) (hs : Star D) (hp : 0 < R) (ht : Icc (0:ℝ) R ×ˢ K ⊆ interior D)
    (ha : IsCompact A) (hm : MapsTo p (Icc (0:ℝ) R ×ˢ K) (interior A))
    (hg : Data l A 2 G g) (hP : Data l D 4 P p)
    (hb : ∀ x ∈ K, ContDiffAt ℝ 2 b₀ x)
    (hpos : ∀ z ∈ Icc (0:ℝ) R ×ˢ K, 0 < (smallCut g b₀ p z).det)
    (hf : LaunchSection K R g b₀ p f)
    (hF : ∀ᶠ i in l, LaunchSection K R (G i) b₀ (P i) (F i)) :
    Data l (startBand K R) 2 F f := by
  have hv := vertex_data hd hs (isCompact_Icc.prod hk) ht ha hm hg hP
    (fun _ hz => hb _ hz.2) hpos
  have hu := hv.fixed (isCompact_Icc.prod hk) (isCompact_Icc.prod hk)
    (radius_in hp) (fun _ hz => radius_reg hp hz)
  have he := vertex_realization hd hs ht hP hf.central (hF.mono fun _ hi => hi.central) b₀ g G
  exact hu.transfer (dense_strip (compact_mem hp).1 hK) hf.smooth (hF.mono fun _ hi => hi.smooth)
    (hf.values hp he.1) ((hF.and he.2).mono fun _ hi => hi.1.values hp hi.2)

end Vacuum.Flow.Optical
