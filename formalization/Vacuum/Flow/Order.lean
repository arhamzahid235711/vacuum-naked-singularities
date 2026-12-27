module

public import Vacuum.Flow.Data

/-!
# Finite angular order for the nonlinear flow

At order n the argument uses n derivatives of the initial map and
n + 1 fixed-time state derivatives of the vector field. Interpolation
in the time coordinate plays no role. The nested compact sets consume
only the available angular margin.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}

variable {K L : Set X} {S : Set E} {f : ℝ → E → E} {F : ι → ℝ → E → E}
  {p : X → E} {P : ι → X → E} {y : ℝ → X → E} {Z : ι → ℝ → X → E}

theorem Bunch.variations [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (h : Bunch a b K S f p y) (hab : a ≤ b) (hc : IsCompact S) (hs : Convex ℝ S)
    (hK : IsCompact K) (hBK : L ⊆ interior K)
    (hf' : Converges l a b S F f) (hp : Data l K (n+1) P p)
    (hz : ∀ᶠ i in l, Bunch a b K S (F i) (P i) (Z i)) :
    ∃ T : ℝ, let S' := S ×ˢ closedBall (0 : X →L[ℝ] E) T
      IsCompact S' ∧ Convex ℝ S' ∧ Bunch a b L S' (tangent X f) (seed p) (first y) ∧
      ∀ᶠ i in l, Bunch a b L S' (tangent X (F i)) (seed (P i)) (first (Z i)) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hd,hd'⟩ := hp.diff
  obtain ⟨M,hM,hm,hm'⟩ := Band.range_bound (isCompact_Icc.prod hc)
    hf'.ref.dcont hf'.derivative
  obtain ⟨R,hR,hr,hr'⟩ := hp.bound hK
  let T := factor M (b-a) * R
  let S' := S ×ˢ closedBall (0 : X →L[ℝ] E) T
  have ha := h.lift hab hf'.ref hc hs hBK hd hM.le hm hR.le hr
  have hi : ∀ᶠ i in l, Bunch a b L S' (tangent X (F i)) (seed (P i)) (first (Z i)) := by
    filter_upwards [hz,hf'.app,hd',hm',hr'] with i hzi hfi hdi hmi hri
    exact hzi.lift hab hfi hc hs hBK hdi hM.le hmi hR.le hri
  have hk : IsCompact S' := hc.prod (isCompact_closedBall _ _)
  have hv : Convex ℝ S' := hs.prod (convex_closedBall _ _)
  exact ⟨T,hk,hv,ha,hi⟩

theorem Bunch.iterate [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (h : Bunch a b K S f p y) (hab : a ≤ b) (hc : IsCompact S) (hs : Convex ℝ S)
    (hK : IsCompact K) (hL : IsCompact L) (hl : L ⊆ interior K)
    (hf : Jets l a b S (n+1) F f) (hp : Data l K n P p)
    (hz : ∀ᶠ i in l, Bunch a b K S (F i) (P i) (Z i)) :
    Jets l a b L n Z y := by
  induction n generalizing E K with
  | zero =>
    exact Jets.zero.mpr ((h.base hab hc hs hf.fields hp hz).mono (hl.trans interior_subset))
  | succ n ih =>
    let _ := FiniteDimensional.completeSpace ℝ E
    have hf' := hf.fields
    have h0 := (h.base hab hc hs hf' hp hz).mono (hl.trans interior_subset)
    obtain ⟨hd,hd'⟩ := hp.diff
    refine Jets.succ.mpr ⟨h0,h.first_active hab hf'.ref hc hs hl hd,?_,?_⟩
    · filter_upwards [hz,hf'.app,hd'] with i hi hi' hdi
      exact hi.first_active hab hi' hc hs hl hdi
    obtain ⟨B,hB,hLB,hBK⟩ := exists_compact_between hL isOpen_interior hl
    obtain ⟨T,hk,hv,ha,hi⟩ := h.variations hab hc hs hK hBK hf' hp hz
    exact ih ha hk hv hB hLB (hf.tangent hc T)
      (hp.next.mono (hBK.trans interior_subset)) hi

theorem Jets.solve [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (hf : Jets l a b S (n+1) F f) (hp : Data l K n P p)
    (h : Bunch a b K S f p y) (hab : a ≤ b) (hc : IsCompact S) (hs : Convex ℝ S)
    (hK : IsCompact K) (hm : MapsTo (Function.uncurry y) (strip a b K) (interior S)) :
    ∃ Z : ι → ℝ → X → E, (∀ᶠ i in l, Bunch a b K S (F i) (P i) (Z i)) ∧
      ∀ L : Set X, IsCompact L → L ⊆ interior K → Jets l a b L n Z y := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨Z,hZ,_⟩ := hf.fields.solve hc hs hab h hK hp.values.1 hm hp.values.2.2
  exact ⟨Z,hZ,fun L hL hl => h.iterate hab hc hs hK hL hl hf hp hZ⟩

end Vacuum.Flow
