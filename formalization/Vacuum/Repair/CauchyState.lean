module

public import Vacuum.Repair.WaveInitial

/-!
# Second-order data and the canonical lifted solution in the certified band
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

variable {ι : Type*} [Fintype ι] {Q : Model ι} {r T R : ℝ} {p : Space} {z : Event}
    {H : Band Q r} {Y : Column (Node ι)} {U : Column ι} {D : Wave.Field (Pairs ι)}

def canonical (Q : Model ι) (U : Column ι) :=
  liftedState (Q.C ∘ evaluate U) U

lemma canonical_eq (h : Solves H.law T p R Y) (hi : Aligned Q p R Y) (hz : z ∈ cyl T p R) :
    ∀ a, canonical Q (field Y) a z = Y a z := by
  rintro ⟨i,_|(_|d)⟩
  · rfl
  · exact Development.field_deriv h hz i
  exact (Development.compatible h hi hz d i).symm

lemma canonical_solves (h : Solves H.law T p R Y) (hi : Aligned Q p R Y) :
    Solves H.law T p R (canonical Q (field Y)) := by
  let Z := canonical Q (field Y)
  have he (a) (z) (hz : z ∈ cyl T p R) : Z a =ᶠ[𝓝 z] Y a := by
    filter_upwards [(cyl_open ..).mem_nhds hz] with y hy
    exact canonical_eq h hi hy a
  have hs (z) (hz : z ∈ cyl T p R) : evaluate Z z = evaluate Y z :=
    funext (canonical_eq h hi hz)
  change Solves H.law T p R Z
  constructor
  · exact fun i z hz => (h.regular i z hz).congr_of_eventuallyEq (he i z hz)
  · intro z hz
    rw [hs z hz]
    exact h.ball z hz
  intro z hz i
  rw [td_congr (he i z hz),h.law z hz,hs z hz]
  simp only [act,Law.freeze,hs z hz,fun j k => sd_congr k (he j z hz)]

structure Evolved (H : Band Q r) (T R : ℝ) (D : Wave.Field (Pairs ι)) (U : Column ι) :
    Prop where
  initial : ∀ i, atTime (U i) 0 = D (false,i)
  derivative : ∀ x, ‖x‖ < R → ∀ i, td (U i) (0,x) = D (true,i) x
  solved : Solution Q T 0 R U
  canonical : Solves H.law T 0 R (Hyper.canonical Q U)

lemma evolve (hT : 0 < T) (h : Solves H.law T 0 R Y)
    (hi : ∀ a, atTime (Y a) 0 = prepare Q D a) :
    Evolved H T R D (field Y) := by
  have ha : Aligned Q 0 R Y := fun x _ => initial_compatible hi x
  refine ⟨fun i => hi (i,fieldSlot),?_,Development.solution h ha,canonical_solves h ha⟩
  intro x hx i
  have hz : (0,x) ∈ cyl T 0 R := by simp [cyl,hT,hx]
  exact (Development.field_deriv h hz i).trans (congrFun (hi (i,rateSlot)) x)

lemma Evolved.in_band (h : Evolved H T R D U) (hz : z ∈ cyl T 0 R) :
    ‖evaluate U z‖ ≤ r := by
  exact (pi_norm_le_iff_of_nonneg H.radius.le).mpr fun i =>
    (norm_le_pi_norm (evaluate (Hyper.canonical Q U) z) (i,fieldSlot)).trans
      (h.canonical.ball z hz)

end Hyper
end Vacuum.Repair
