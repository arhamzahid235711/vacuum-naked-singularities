module

public import Vacuum.Fixed.Continuity
public import Vacuum.Fixed.Cut
import SpernerBrouwer.Convex

/-!
# Two distinct fixed points of the cap equations

The variables are the round curl at order k+2 (equivalently, a
coexact twist at order k+3) and the expansion minus 2 at order k+1.
The cap is evaluated in the topology one order lower. Its output
coefficients still carry their high weights. The geometric inputs
are the emitted expansion, cut remainder, and chart estimates.
-/

@[expose] public section
noncomputable section
open Filter Topology Metric Set
namespace Vacuum.Fixed

abbrev Inputs := Coeff × Coeff

/-- Inputs with weights reduced by a single order. -/
def inputs (v c : Coeff) : Inputs := (lower 1 v, lower 0 c)

def domain (z : Coeff) (r d : ℝ) : Set Inputs :=
  compactBall 1 z r ×ˢ compactBall 0 0 d

theorem inputs_mem {v c z : Coeff} {r d : ℝ} :
    inputs v c ∈ domain z r d ↔ ‖v-z‖ ≤ r ∧ ‖c‖ ≤ d := by
  simp only [inputs, domain, compactBall, Set.mem_prod, (lower_injective _).mem_set_image,
    mem_closedBall_iff_norm, sub_zero]

/-- Geometric outputs at a pair of trial data, before identifying
the trial cut with the emitted one. -/
structure Cap where
  expansion : Coeff
  displacement : Coeff
  charts : Charts
  metricError : ℝ
  angleError : ℝ
  cutError : ℝ

/-- The analytic inputs common to the two prescriptions. Only
coordinate continuity of the expansion is required. -/
structure Emission (k : ℕ) (F : Inputs → Cap) (z : Coeff) (r d : ℝ) : Prop where
  bound : ∀ x ∈ domain z r d, ‖(F x).expansion‖ ≤ d
  continuous : ∀ i, ContinuousOn (fun x ↦ (F x).expansion i) (domain z r d)
  cut : ∀ v c, inputs v c ∈ domain z r d →
    let a := F (inputs v c)
    CutRemainder k c a.expansion a.displacement a.cutError
  small : ∀ x ∈ domain z r d, (F x).cutError < 8/7

variable {k n : ℕ} {F : Inputs → Cap} {z : Coeff} {r d s : ℝ}

/-- The additional input specific to projection in the marked
angles. It puts no smallness condition on the whole pullback. -/
structure Marking (n : ℕ) (F : Inputs → Cap) (z : Coeff) (r d s : ℝ) : Prop where
  seed : ‖z‖ ≤ s
  near : ∀ x ∈ domain z r d, (F x).charts.Near n (F x).metricError (F x).angleError
  target : ∀ x ∈ domain z r d, (F x).charts.TargetBound n z (F x).angleError s
  control : Charts.Control (fun x ↦ (F x).charts) (domain z r d)

theorem Emission.continuous_lower (H : Emission k F z r d) :
    ContinuousOn (fun x ↦ lower 0 (F x).expansion) (domain z r d) := by
  intro x hx
  exact lower_tendsto (f := fun y ↦ (F y).expansion) 0
    (eventually_mem_nhdsWithin.mono fun y hy ↦ H.bound y hy)
    (fun i ↦ (H.continuous i x hx).tendsto)

/-- The common compactness argument. Its output is expressed at
the original orders. The last equality is displacement detection. -/
theorem Emission.close (H : Emission k F z r d) (hr : 0 ≤ r) (hd : 0 ≤ d)
    {V : Inputs → Coeff} (hv : ContinuousOn (fun x ↦ lower 1 (V x)) (domain z r d))
    (hb : MapsTo V (domain z r d) (closedBall z r)) :
    ∃ v c, ‖v-z‖ ≤ r ∧ ‖c‖ ≤ d ∧ V (inputs v c) = v ∧
      (F (inputs v c)).expansion = c ∧ (F (inputs v c)).displacement = 0 := by
  let g (x : Inputs) := inputs (V x) (F x).expansion
  have hconv : Convex ℝ (domain z r d) :=
    (compactBall_convex _ _ _).prod (compactBall_convex _ _ _)
  have hcomp : IsCompact (domain z r d) :=
    (compactBall_isCompact _ _ _).prod (compactBall_isCompact _ _ _)
  have hn : (domain z r d).Nonempty :=
    (compactBall_nonempty _ _ hr).prod (compactBall_nonempty _ _ hd)
  have hg : ContinuousOn g (domain z r d) := hv.prodMk H.continuous_lower
  have hm : MapsTo g (domain z r d) (domain z r d) :=
    fun x hx ↦ inputs_mem.mpr ⟨mem_closedBall_iff_norm.mp (hb hx), H.bound x hx⟩
  obtain ⟨x, hx, he⟩ := SpernerBrouwer.exists_fixedPoint_of_mapsTo_isCompact
    hconv hn hcomp (Subset.refl _) hg hm
  obtain ⟨hv', hc'⟩ := inputs_mem.mp (hm hx)
  have hc : (F (g x)).expansion = (F x).expansion := by rw [he]
  have hd' := (H.cut _ _ (hm hx)).detect (H.small _ (hm hx))
  exact ⟨V x, (F x).expansion, hv', hc', congrArg V he, hc, hd'.mp hc⟩

/-- GC-027e, the projected prescription in the true angles. -/
theorem projected (H : Emission k F z r d) (M : Marking n F z r d s)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : ∀ x ∈ domain z r d, invBound n * ((F x).metricError + (F x).angleError) ≤ 1/2)
    (hb : ∀ x ∈ domain z r d,
      6 * invBound n * ((F x).metricError + (F x).angleError) * s ≤ r) :
    ∃ v c, ‖v-z‖ ≤ r ∧ ‖c‖ ≤ d ∧ (F (inputs v c)).expansion = c ∧
      (F (inputs v c)).displacement = 0 ∧ (F (inputs v c)).charts.Prescribed n z v := by
  let V (x : Inputs) := (F x).charts.twist n z
  have hm : MapsTo V (domain z r d) (closedBall z r) := by
    intro x hx
    exact mem_closedBall_iff_norm.mpr
      (((M.near x hx).twist_bound (hs x hx) M.seed (M.target x hx)).trans (hb x hx))
  have hc := M.control.continuous_twist M.near hs hm
  obtain ⟨v,c,hv,hc',he,ha,hd'⟩ := H.close hr hd hc hm
  have hx := inputs_mem.mpr ⟨hv,hc'⟩
  have hp := (M.near _ hx).solves_projections (hs _ hx) z
  change (F (inputs v c)).charts.Prescribed n z (V (inputs v c)) at hp
  rw [show V (inputs v c) = v from he] at hp
  exact ⟨v,c,hv,hc',ha,hd',hp⟩

/-- GC-027i, with the twist prescribed in conformal angles.
No projected inverse or marked target hypothesis is used. -/
theorem conformal (H : Emission k F z r d) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ∃ c, ‖c‖ ≤ d ∧ (F (inputs z c)).expansion = c ∧
      (F (inputs z c)).displacement = 0 := by
  obtain ⟨v,c,-,hc,he,ha,hd'⟩ := H.close hr hd (V := fun _ ↦ z)
    continuousOn_const (fun _ _ ↦ mem_closedBall_self hr)
  change z = v at he
  subst v
  exact ⟨c,hc,ha,hd'⟩

end Vacuum.Fixed
