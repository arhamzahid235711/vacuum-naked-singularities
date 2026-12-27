module

public import Vacuum.Vertex.Screen
public import Vacuum.Flow.Sample

/-!
# Stability of the optical data through the regular vertex

Four derivatives on the parametrization suffice. One gives the angular
variation. A second removes the common zero in affine distance. The two
remaining derivatives control the full profile on the smaller chart.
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

theorem jacobi_data (h : Data l D (n+1) P p) (hd : IsCompact D) :
    Data l D n (fun i => Jac (P i)) (Jac p) := by
  have hc : ContDiff ℝ n (fun L : ℝ × X →L[ℝ] Vec =>
      L.comp (ContinuousLinearMap.inr ℝ ℝ X)) := contDiff_id.clm_comp contDiff_const
  exact (h.derivativeOn hd).project hd fun _ _ => hc.contDiffAt

theorem vertex_data (hd : IsCompact D) (hs : Star D) (ht : IsCompact T) (hk : T ⊆ interior D)
    (ha : IsCompact A) (hm : MapsTo p T (interior A))
    (hg : Data l A 2 G g) (hp : Data l D 4 P p)
    (hb : ∀ z ∈ T, ContDiffAt ℝ 2 b₀ z.2)
    (hpos : ∀ z ∈ T, 0 < (smallCut g b₀ p z).det) :
    Data l T 2 (fun i => vertexCut (G i) b₀ (P i)) (vertexCut g b₀ p) := by
  have hj := (jacobi_data hp hd).quotient hd hs hk
  have hp' : Data l T 2 P p := ((hp.thin hd).thin hd).mono (hk.trans interior_subset)
  have hG := hg.through hp' ha ht hm
  have hB : Data l T 2 (fun _ z => b₀ z.2) (fun z => b₀ z.2) :=
    Data.static fun z hz => (hb z hz).comp z contDiffAt_snd

  have hc : Data l T 2 (fun i => smallCut (G i) b₀ (P i)) (smallCut g b₀ p) :=
    ((hG.both hj ht).both hB ht).project (φ := gram) ht fun _ _ => gram_smooth.contDiffAt
  exact hc.project (φ := fun A => normalize (A,1)) ht fun z hz =>
    (normalize_reg (p := (smallCut g b₀ p z,1)) (hpos z hz) one_pos).comp (f := fun w : Screen => (w,1)) (smallCut g b₀ p z)
      (contDiffAt_id.prodMk contDiffAt_const)

def Central (T : Set (ℝ × X)) (p : ℝ × X → Vec) :=
  ∀ z ∈ T, ∀ᶠ y in 𝓝 z.2, p (0,y) = p (0,z.2)

def Actual (T : Set (ℝ × X)) (g : Vec → Bilinear) (b₀ : X → Fin 2 → X)
    (p : ℝ × X → Vec) :=
  ∀ z ∈ T, 0 < z.1 → vertexCut g b₀ p z = normalize (cutOf g b₀ p z,z.1)


theorem vertex_realization (hd : IsCompact D) (hs : Star D) (hk : T ⊆ interior D)
    (hp : Data l D 4 P p) (hc : Central T p) (hC : ∀ᶠ i in l, Central T (P i))
    (b₀ : X → Fin 2 → X) (g : Vec → Bilinear) (G : ι → Vec → Bilinear) :
    Actual T g b₀ p ∧ ∀ᶠ i in l, Actual T (G i) b₀ (P i) := by
  have hj := jacobi_data hp hd
  have ha := (hj.derivativeOn hd).values
  constructor
  · exact fun z hz h0 => vertex_physical _ _ hs (interior_subset (hk hz)) h0 hp.diff.1 (hc z hz)
      hj.diff.1 ha.1
  · filter_upwards [hC,hp.diff.2,hj.diff.2,ha.2.1] with i hi hP hJ hA z hz h0
    exact vertex_physical _ _ hs (interior_subset (hk hz)) h0 hP (hi z hz) hJ hA

end Vacuum.Flow.Optical
