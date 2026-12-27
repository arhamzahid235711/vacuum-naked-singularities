module

public import Vacuum.Cap.FlatRates

/-! The two normal equations used before incoming Codazzi.
The integrating factors remove precisely the non-small trace terms. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter
open scoped Topology ComplexConjugate

theorem boost_regular {M : Lorentz} {E : Tetrad} {x : Vec} (h : OpticalAt M E x) :
    DifferentiableAt ℝ (boostPair M E) x :=
  mk_diff (div_diff (h.rot_diff 2 0 1).neg 2) (div_diff (h.rot_diff 3 0 1).neg 2)

namespace Face

variable {P : Face} {x : Vec}

theorem Germ.trace_law (h : P.Germ x) :
    rate 2 P.traceN x =
      -change (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar)
        (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar) x -
      change (Bm P.M P.E) (Bm P.N P.F) (fun y => conj (Bm P.M P.E y))
        (fun y => conj (Bm P.N P.F y)) x := by
  have he : P.traceN =ᶠ[𝓝 x] (P.system 0).scalar := by
    filter_upwards [h.left.optical_near,h.right.optical_near] with y hy gy
    exact congrArg₂ HSub.hSub hy.scalarN_eq.symm gy.scalarN_eq.symm
  rw [rate,normal,D_congr he,he.eq_of_nhds]
  have hz : D (axis 0) (P.system 0).scalar x =
      D (P.E 0 x) (shapeScalar P.M P.E 0) x - D (P.F 0 x) (shapeScalar P.N P.F 0) x := by
    rw [h.N_left,h.N_right]
    exact D_sub _ (h.left.scalar_diff 0) (h.right.scalar_diff 0)
  rw [hz,N_incoming h.left h.vacuum_left,N_incoming h.right h.vacuum_right]
  simp only [system,physical,System.difference,Pi.sub_apply,trace_entry h.left,trace_entry h.right,
    change]
  ring

theorem Germ.boost_law (h : P.Germ x) :
    rate 1 P.boost x = P.wave 1 x -
      change (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar)
        (boostPair P.M P.E) (boostPair P.N P.F) x -
      change (Bm P.M P.E) (Bm P.N P.F) (fun y => conj (boostPair P.M P.E y))
        (fun y => conj (boostPair P.N P.F y)) x := by
  have hz : normal P.boost x = D (P.E 0 x) (boostPair P.M P.E) x -
      D (P.F 0 x) (boostPair P.N P.F) x := by
    rw [h.N_left,h.N_right]
    exact D_sub _ (boost_regular h.left) (boost_regular h.right)
  rw [rate,hz,N_boost h.left h.vacuum_left,N_boost h.right h.vacuum_right,
    trace_entry h.left,trace_entry h.right]
  simp only [boost,Pi.sub_apply,change,wave]
  ring

namespace Sample

variable {n : ℕ} {ε : ℝ} (h : P.Sample n x ε)
include h

theorem trace_two : ContDiffAt ℝ 2 P.traceN x :=
  (h.entry_two .Bbar).congr_of_eventuallyEq h.traceN_germ

theorem trace_rate : normSq (rate 2 P.traceN x) ≤ 16 * P.exposure ε x := by
  have ht := h.linear .Bbar
  have hb : P.Linear ε x (Bm P.M P.E) (Bm P.N P.F) := h.linear .Bm
  rw [h.here.trace_law]
  apply (norm_sub _ _).trans
  rw [normSq_neg]
  linarith only [ht.product ht h.region,hb.product hb.conj h.region]

theorem boost_rate : normSq (rate 1 P.boost x) ≤ 36 * P.exposure ε x := by
  have ht := h.linear .Bbar
  have hb : P.Linear ε x (Bm P.M P.E) (Bm P.N P.F) := h.linear .Bm
  have ha := (P.wave_one x).trans (P.exposure_curvature ε x)
  rw [h.here.boost_law]
  apply (norm_sub _ _).trans
  have hk := ht.product h.linear_boost h.region
  have hv := hb.product h.linear_boost.conj h.region
  have hr := norm_sub (P.wave 1 x)
    (change (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar)
      (boostPair P.M P.E) (boostPair P.N P.F) x)
  linarith only [hk,hv,ha,hr,P.exposure_nonneg ε x]

theorem trace_angle {i : Slot} (hi : Horizontal i) :
    normSq (rate 2 (D (axis i) P.traceN) x) ≤ 160 * (loss x * P.exposure ε x) := by
  let T := change (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar)
    (connectionField P.M P.E .Bbar) (connectionField P.N P.F .Bbar)
  let B := change (Bm P.M P.E) (Bm P.N P.F) (fun y => conj (Bm P.M P.E y))
    (fun y => conj (Bm P.N P.F y))
  have he : rate 2 P.traceN =ᶠ[𝓝 x] fun y => -T y - B y :=
    h.near.mono fun _ hy => hy.trace_law
  have ht := h.term .Bbar (.inl rfl)
  have hb : P.Term ε x (Bm P.M P.E) (Bm P.N P.F) := h.term .Bm (.inr (.inl rfl))
  have hT : DifferentiableAt ℝ T x := ht.change_diff ht
  have hB : DifferentiableAt ℝ B x := hb.change_diff hb.conjugate
  have ha : D (axis i) (fun y => -T y) x = -D (axis i) T x := by simp [D]
  rw [rate_angular h.trace_two h.region hi,D_congr he,D_sub _ hT.fun_neg hB,ha]
  apply (norm_sub _ _).trans
  rw [normSq_neg]
  unfold T B
  linarith only [ht.derivative ht hi h.region,hb.derivative hb.conjugate hi h.region]

end Sample

end Face
end Vacuum.Cap.Comparison
