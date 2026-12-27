module

public import Vacuum.Geometry.AnnularRecovery
public import Vacuum.Geometry.AngularSigned

/-!
Divergence naturality and the actual commuted vacuum current.
Presenting the recovered estimate only on the unit squares avoids
demanding an extra geometric norm on a chart overlap.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Filter Set
open scoped Topology

theorem Lorentz.IsometryAt.divergence {M N : Lorentz} {Φ X Y : Vec → Vec} {x : Vec}
    (h : M.IsometryAt N Φ x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y (Φ x)) (he : Y ∘ Φ =ᶠ[𝓝 x] Lorentz.push Φ X) :
    N.divergence Y (Φ x) = M.divergence X x := by
  let A := LinearEquiv.ofBijective (fderiv ℝ Φ x).toLinearMap ⟨h.injective,h.surjective⟩
  let B := (M.nabla X x).comp A.symm.toLinearMap
  have hh (v : Vec) : N.cov id v Y (Φ x) = A (B v) := by
    obtain ⟨w,rfl⟩ := A.surjective v
    simp only [B,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    exact h.push_along w hX hY he
  unfold Lorentz.divergence
  simp only [hh]
  apply (Lorentz.trace_cyclic A.toLinearMap B).trans
  simp [B,Lorentz.nabla]

namespace Spin.Spherical.Round

open Calc Shell

variable {n : ℕ} {M N : Lorentz} {E F : Tetrad} {r : Wedge} {a b x : Vec}

theorem AngularPiece.divergence (h : AngularPiece n M N E F r a b) (C : Cutoff)
    (hx : x ∈ r.strip a b ∩ collar) (hn : x 0 ≠ 0) :
    N.divergence (hierarchy n C N F) (changeChart x) =
      M.divergence (hierarchy n C M E) x := by
  have hh := h.covered hx
  exact hh.overlap.isometry.divergence (h.front.hierarchy_diff C hx.1 hn)
    (h.back.hierarchy_diff C (h.box.change_strip hx).1 (by rwa [change_u]))
    (hh.germ.mono fun _ hp => hp.hierarchy_transfer C)

end Spin.Spherical.Round
end Vacuum.Geometry
