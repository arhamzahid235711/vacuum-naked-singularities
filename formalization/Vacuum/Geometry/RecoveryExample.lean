module

public import Vacuum.Geometry.ReferenceSigned
public import Vacuum.Geometry.RecoverySigned

/-!
All the recovery inputs are satisfied on the two positive-volume
tiles used for the signed estimate.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Reference

open Shell Filter Set MeasureTheory
open scoped Topology

variable {x : Vec} {D ε : ℝ} {K : Set Vec} {n : ℕ} {ν : Measure Vec}

theorem angular_zero (n : ℕ) (hx : x ∈ region) (i : Entry) :
    angularSum n (connectionField spacetime field i) x = 0 := by
  have he : connectionField spacetime field i =ᶠ[𝓝 x] (fun _ => 0) :=
    (region_open.eventually_mem hx).mono fun _ hy => connection_zero hy i
  have hh (j : Slot) : sumSq n (du j (connectionField spacetime field i)) x = 0 := by
    apply square_zero
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    rw [du,D_congr hy,D_const]
  simp [angularSum,hh]

theorem extra (h : ShellNorms n spacetime field ν K D ε) :
    RecoveryNorms n spacetime field ν K D ε := by
  obtain ⟨G,F,hg,hf,he⟩ := h.mixed
  have hb : angularSum n (Bm spacetime field) =ᵐ[ν] fun _ => 0 :=
    he.mono fun _ hy => angular_zero n hy.point.inside.1 .Bm
  refine ⟨h.nonneg,h.region,h.volume_le,h.curvature,h.curvature_le,
    (integrable_zero _ _ _).congr hb.symm,?_,G,F,hg,hf,?_⟩
  · rw [integral_congr_ae hb,integral_zero]
    exact sq_nonneg _
  · filter_upwards [he] with y hy
    have hc : angularSum n (Cbar spacetime field) y = 0 := angular_zero n hy.point.inside.1 .Cbar
    exact ⟨hy,by rw [hc,add_zero]; exact hy.high⟩

theorem recovery_realized :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
      RecoveryNorms n spacetime field (spacetime.volumeOn (Icc a b)) boxes D 0 ∧
      RecoveryNorms n spacetime field (spacetime.volumeOn (Icc c d)) boxes D 0 := by
  obtain ⟨D,hD,hd⟩ := bound
  exact ⟨D,hD,fun n => ⟨extra (left_tile.norms n subset_union_left hD hd),
    extra (right_tile.norms n subset_union_right hD hd)⟩⟩

end Vacuum.Geometry.Spin.Spherical.Calc.Reference
