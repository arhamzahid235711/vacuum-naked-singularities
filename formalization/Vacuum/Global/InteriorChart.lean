module

public import Vacuum.Global.FrontInterior

/-!
# Smooth test charts in a potentially rough spacetime

The test chart used to compute a curvature component can depend on
the point and the approximating null hypersurface. It does not have
to be an atlas element. Only a local C² isometry into a smooth
coordinate patch is required.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global
open Geometry Geometry.Spin

variable {M N : Lorentz} {T U : Vec → Vec} {Φ : Vec → Vec} {x : Vec}

theorem ChartIsometry.rm (h : ChartIsometry M N T U Φ x) (a b c d : Vec) :
    N.rm (Φ x) (fderiv ℝ Φ x a) (fderiv ℝ Φ x b) (fderiv ℝ Φ x c) (fderiv ℝ Φ x d) =
      M.rm x a b c d := by
  unfold Lorentz.rm
  rw [h.curvature]
  exact (h.jets.self_of_nhds.metric.self_of_nhds _ _).symm

def pushedTetrad (E : Tetrad) (Φ : Vec → Vec) (x : Vec) : Tetrad :=
  fun i _ => fderiv ℝ Φ x (E i x)

theorem ChartIsometry.tidal (h : ChartIsometry M N T U Φ x) (E : Tetrad) :
    tidalSquare N (pushedTetrad E Φ x) (Φ x) = tidalSquare M E x := by
  simp only [tidalSquare,components,pushedTetrad,h.rm]

namespace Ambient
variable {X I : Type*} [TopologicalSpace X] (A : Ambient X I)

/-- An interior chart, allowed to depend on the marked event. The
local transformation goes from the auxiliary Lorentz metric to a
metric in the given atlas. -/
def InteriorChart (V : Set X) (M : Lorentz) (x : Vec) : Prop :=
  ∃ y ∈ V, ∃ i, y ∈ (A.base i).source ∧
    ∃ (N : Lorentz) (T U Φ : Vec → Vec),
      ChartIsometry M N T U Φ x ∧ A.base i y = Φ x ∧
      (A.data i).Γ =ᶠ[𝓝 (A.base i y)] N.Γ

namespace InteriorChart
variable {A} {V : Set X} (h : A.InteriorChart V M x)
include h

theorem tidal (E : Tetrad) : A.InteriorTidal V (tidalSquare M E x) := by
  obtain ⟨y,hy,i,hi,N,T,U,Φ,he,hp,hg⟩ := h
  refine ⟨y,hy,i,hi,N,pushedTetrad E Φ x,?_,hg,?_⟩
  · rw [hp]
    exact he.tgt
  · rw [hp]
    exact he.tidal E

theorem nonflat {u v w : Vec} (hne : M.R x u v w ≠ 0) : A.Nonflat V := by
  obtain ⟨y,hy,i,hi,N,T,U,Φ,he,hp,hg⟩ := h
  have hm : A.base i y ∈ N.domain := by rw [hp]; exact he.tgt
  refine nonflat_of_lorentz hy hi hm hg (u := fderiv ℝ Φ x u)
    (v := fderiv ℝ Φ x v) (w := fderiv ℝ Φ x w) ?_
  rw [hp,he.curvature]
  obtain ⟨J,hJ⟩ := he.jets.self_of_nhds.invertible
  rw [← hJ]
  exact J.map_ne_zero_iff.mpr hne

end InteriorChart
end Ambient
end Vacuum.Global
