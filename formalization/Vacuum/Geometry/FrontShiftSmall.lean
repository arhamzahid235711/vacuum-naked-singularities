module

public import Vacuum.Geometry.FrontOuterDrift
public import Vacuum.Geometry.GaugeSobolev
import Mathlib.Tactic.Linarith

/-! First derivatives and zeroth-order smallness of the shift on
every true front cut, from the signed geometry measurements. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set Complex
open scoped Topology

def index (i : Fin 2) : Slot := ![2,3] i

variable {M N : Lorentz} {E L : Tetrad} {x : Vec} {z : Point} {e B a b v : ℝ} {n : ℕ}

theorem horizontal_index (i : Fin 2) : Horizontal (index i) := by
  fin_cases i <;> simp [Horizontal,index]

theorem angles_norm (hB : 0 ≤ B) (hx : ∀ i, Horizontal i → ‖x i‖ ≤ B) :
    ‖angles x‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).mpr fun i => by
    have h := hx _ (horizontal_index i)
    fin_cases i <;> exact h

theorem velocity_part (i : Fin 2) (he : DifferentiableAt ℝ (E 1) (place 0 v z)) :
    D (dir i) (velocity E v) z = angles (D (axis (index i)) (E 1) (place 0 v z)) := by
  change D _ (angles ∘ (E 1 ∘ place 0 v)) _ = _
  rw [D_comp _ angles.differentiableAt (he.comp z (place_deriv 0 v z).differentiableAt),
    D_comp _ he (place_deriv 0 v z).differentiableAt,place_d]
  have hh : inject (dir i) = axis (index i) := by
    ext j; fin_cases i <;> fin_cases j <;> rfl
  rw [hh,D,ContinuousLinearMap.fderiv]

theorem velocity_slow (hB : 0 ≤ B) (hn : 1 ≤ n)
    (he : DifferentiableAt ℝ (E 1) (place 0 v z))
    (hs : ∀ i, Horizontal i → sumSq n (shift E i) (place 0 v z) ≤ B^2) :
    Slow (velocity E v) z B := by
  constructor
  · apply angles_norm hB
    intro i hi
    have hh := (sumSq_ge (I:=[]) (Nat.zero_le n) _ _).trans (hs _ hi)
    rw [iter,shift,normSq_eq_norm_sq,norm_real] at hh
    exact le_of_sq_le_sq hh hB
  intro j
  rw [velocity_part j he]
  apply angles_norm hB
  intro i hi
  have hh := (sumSq_ge (I:=[index j]) hn _ _).trans (hs _ hi)
  have ht : conormal (index j) (place 0 v z) = axis (index j) := by
    fin_cases j <;> simp [index,conormal]
  simp only [iter,du,ht] at hh
  unfold shift at hh
  rw [D_ofReal (differentiableAt_pi.mp he i),D_component _ _ he,normSq_eq_norm_sq,norm_real] at hh
  exact le_of_sq_le_sq hh hB

theorem low_shift (h : RayBudget n M E (RatioBand.strip a b) e B) (ha : a < b)
    (hx : x ∈ RatioBand.strip a b) {i : Slot} (hi : Horizontal i) :
    sumSq (low n) (shift E i) x ≤ B^2 := by
  apply RatioBand.pointwise_le ha _ (continuousOn_const (c:=B^2)) _ hx
  · exact fun y hy => (sumSq_cont (shift_reg ((h.frame_high y hy 1).of_le
      (Nat.cast_le.mpr ((low_le n).trans (by omega)))) i)).continuousWithinAt
  · filter_upwards [h.low_geom] with y hy
    rw [shift_velocity E hi]
    exact (velocity_ge _ _ _ _ _).trans hy

theorem mild_of_geometry (hB : 0 ≤ B) (hn : 1 ≤ n)
    (h : RayBudget n M E (RatioBand.strip a b) e B)
    (ha : a < b) (h₀ : (0:ℝ) ∈ Icc a b) : Mild E B := by
  intro t ht y hy
  have hm := RatioBand.tile ht (show (0:ℝ)/t ∈ Icc a b by rwa [zero_div]) y hy
  exact velocity_slow hB (n:=low n) (by unfold low; omega)
    ((h.frame_high _ hm 1).differentiableAt (by simp)) fun _ hi => low_shift h ha hm hi

theorem crosses_of_joined (h : ∀ v ∈ doubled, joined M N E L 0 v) : Crosses E L :=
  fun _ hv _ hy => (h _ hv _ hy).normal.self_of_nhds _ (.inr rfl)

end Vacuum.Geometry.Spin.Spherical.Round.Front
