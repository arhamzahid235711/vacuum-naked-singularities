module

public import Vacuum.Vertex.Compact
public import Vacuum.Splice.Parametric

/-!
# Regular finite slabs of the marked cone

On a slab bounded away from both endpoints and the singular front,
three derivatives on the map suffice. The map here uses compactified
time as its first coordinate.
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

theorem compact_strict (ha : 0 < α) (hab : α < β) : compact α < compact β := by
  have hb := ha.trans hab
  exact (div_lt_div_iff₀ (by positivity : 0 < 1+α) (by positivity : 0 < 1+β)).mpr
    (by nlinarith)

theorem regular_cuts (ht : IsCompact T) (ha : IsCompact A)
    (hp : Data l T 3 P p) (hm : MapsTo p T (interior A))
    (hg : Data l A 2 G g) (hb : ∀ z ∈ T, ContDiffAt ℝ 2 b₀ z.2)
    (hpos : ∀ z ∈ T, 0 < (cutOf g b₀ p z).det)
    (hu : ∀ z ∈ T, z.1 ∈ Ioo (0:ℝ) 1) :
    Data l T 2 (fun i => compactCut (G i) b₀ (P i)) (compactCut g b₀ p) := by
  have hj := jacobi_data hp ht
  have hG := hg.through (hp.thin ht) ha ht hm
  have hB : Data l T 2 (fun _ z => b₀ z.2) (fun z => b₀ z.2) :=
    Data.static fun z hz => (hb z hz).comp z contDiffAt_snd
  have hc : Data l T 2 (fun i => cutOf (G i) b₀ (P i)) (cutOf g b₀ p) :=
    ((hG.both hj ht).both hB ht).project (φ := gram) ht fun _ _ => gram_smooth.contDiffAt

  have ht' : Data l T 2 (fun _ z => Vacuum.Optical.affine z.1)
      (fun z => Vacuum.Optical.affine z.1) :=
    Data.static fun z hz => contDiffAt_fst.div (contDiffAt_const.sub contDiffAt_fst)
      (sub_pos.mpr (hu z hz).2).ne'
  exact (hc.both ht' ht).project (φ := normalize) ht (fun z hz =>
    normalize_reg (hpos z hz) (affine_pos (hu z hz)))

structure Slab (l : Filter ι) (K : Set X) (α β : ℝ) (b₀ : X → Fin 2 → X)
    (F : ι → ℝ × X → Profile) (f : ℝ × X → Profile) where
  P : ι → ℝ × X → Vec
  p : ℝ × X → Vec
  A : Set Vec
  G : ι → Vec → Bilinear
  g : Vec → Bilinear
  ha : IsCompact A
  param : Data l (middle K α β) 3 P p
  maps : MapsTo p (middle K α β) (interior A)
  metric : Data l A 2 G g
  det : ∀ z ∈ middle K α β, 0 < (cutOf g b₀ p z).det
  identity : ∀ z ∈ middle K α β, compactCut g b₀ p =ᶠ[𝓝 z] f
  identities : ∀ᶠ i in l, ∀ z ∈ middle K α β, compactCut (G i) b₀ (P i) =ᶠ[𝓝 z] F i

theorem Slab.data (h : Slab l K α β b₀ F f)
    (hk : IsCompact K) (hb : ∀ x ∈ K, ContDiffAt ℝ 2 b₀ x) (hp : 0 < α) (hw : α < β) :
    Data l (middle K α β) 2 F f :=
  (regular_cuts (isCompact_Icc.prod hk) h.ha h.param h.maps h.metric
    (fun _ hz => hb _ hz.2) h.det (fun _ hz => (inverse_time hp hw hz.1).1)).germs
    h.identity h.identities

end Vacuum.Flow.Optical
