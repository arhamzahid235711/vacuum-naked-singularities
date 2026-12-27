module

public import Vacuum.Fixed.MovingAngles
import Mathlib.Tactic.Linarith

/-!
# Continuity of the projected inverse by its physical moments

Convergence one order lower in the metric, the height and the twist
is enough to pass both equations mode by mode. Neither a uniform
bound nor continuity for the full composition operator at the lower
Sobolev order enters this argument.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Fixed.Zonal.Moving

variable {X : Type*} [PseudoMetricSpace X] {S : Set X} {T : X → Charts}
    {g : X → Profile} {r : X → Relabel} {k n : ℕ} {z : Coeff} {b : ℝ}
    (h : Moving k S T g r)
include h

theorem coord (hk : 8 ≤ k) (hs : IsCompact S) {x : X} (hx : x ∈ S)
    {w : ℕ → X} (hw : Tendsto w atTop (𝓝[S] x))
    {v : Coeff} {f : ℕ → Coeff} (hb : ∀ i, f i ∈ closedBall z b)
    (hv : Tendsto (fun i => lower 1 (f i)) atTop (𝓝 (lower 1 v))) (a : ℕ) :
    Tendsto (fun i => (T (w i)).markedA (f i) a) atTop (𝓝 ((T x).markedA v a)) ∧
    Tendsto (fun i => (T (w i)).markedB (f i) a) atTop (𝓝 ((T x).markedB v a)) := by
  let K := compactBall 1 z b
  have hK : IsCompact K := compactBall_isCompact _ _ _
  have hi : ∀ i, lower 1 (f i) ∈ K := fun i => mem_image_of_mem _ (hb i)
  have hc := hK.isClosed.mem_of_tendsto hv (Eventually.of_forall hi)
  obtain ⟨hw₀,hw₁⟩ := tendsto_nhdsWithin_iff.mp hw
  have hp : Tendsto (fun i => (w i,lower 1 (f i))) atTop
      (𝓝[S ×ˢ K] (x,lower 1 v)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw₀.prodMk_nhds hv,hw₁.mono (fun i h' => ⟨h',hi i⟩)⟩
  obtain ⟨ha,hb'⟩ := h.moments hk hs hK (2*a)
  constructor
  · rw [(h.record hk hx v).1.coordinate a]
    exact (((ha _ ⟨hx,hc⟩).tendsto.comp hp).const_mul _).congr'
      (hw₁.mono fun i h' => ((h.record hk h' (f i)).1.coordinate a).symm)
  rw [(h.record hk hx v).2.coordinate a]
  exact (((hb' _ ⟨hx,hc⟩).tendsto.comp hp).const_mul _).congr'
    (hw₁.mono fun i h' => ((h.record hk h' (f i)).2.coordinate a).symm)

theorem limit (hk : 8 ≤ k) (hs : IsCompact S) {x : X} (hx : x ∈ S)
    {w : ℕ → X} (hw : Tendsto w atTop (𝓝[S] x))
    {v : Coeff} {f : ℕ → Coeff} (hb : ∀ i, f i ∈ closedBall z b)
    (hv : Tendsto (fun i => lower 1 (f i)) atTop (𝓝 (lower 1 v)))
    (he : ∀ i, (T (w i)).Prescribed n z (f i)) : (T x).Prescribed n z v := by
  constructor
  · funext i
    apply tendsto_nhds_unique_of_eventuallyEq
      ((h.coord hk hs hx hw hb hv (i.val+1)).1.const_mul (freq (i.val+1)^2))
      tendsto_const_nhds
    exact Eventually.of_forall fun j => congrFun (he j).1 i
  apply lp.ext
  funext i
  rw [high_apply,high_apply]
  split
  · rfl
  next hi =>
    apply tendsto_nhds_unique_of_eventuallyEq
      (h.coord hk hs hx hw hb hv i).2 tendsto_const_nhds
    refine Eventually.of_forall fun j => ?_
    have hj := congrArg (fun y : Coeff => y i) (he j).2
    simp only [high_apply,ite_eq_right hi] at hj
    exact hj

theorem continuous_twist (hk : 8 ≤ k) (hs : IsCompact S) {p t : X → ℝ}
    (hn : ∀ x ∈ S, (T x).Near n (p x) (t x))
    (hu : ∀ x ∈ S, invBound n * (p x + t x) ≤ 1/2)
    (hb : MapsTo (fun x => (T x).twist n z) S (closedBall z b)) :
    ContinuousOn (fun x => lower 1 ((T x).twist n z)) S := by
  apply lower_continuousOn_of_graph hb
  intro x w v hx hm hw hv
  exact (hn x hx).unique_twist (hu x hx)
    (h.limit hk hs hx hw (fun i => hb (hm i)) hv
      (fun i => (hn _ (hm i)).solves_projections (hu _ (hm i)) z))

end Vacuum.Fixed.Zonal.Moving
