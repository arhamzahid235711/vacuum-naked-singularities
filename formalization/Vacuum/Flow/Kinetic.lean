module

public import Vacuum.Flow.Evolution

/-!
# Recovery of position and affine distance through two derivatives

For a position projection J the identity J f = V expresses that
the projected velocity is already a component of the state. Thus
the whole first jet of position is an explicit linear function of
the state and its angular variation.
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
variable {T : Set (ℝ × X)}

variable {J V₀ : E →L[ℝ] V}

def Position (a b : ℝ) (S : Set E) (f : ℝ → E → E) (J V₀ : E →L[ℝ] V) :=
  ∀ t ∈ Icc a b, ∀ u ∈ S, J (f t u) = V₀ u

def recover (J V₀ : E →L[ℝ] V) (p : E × (X →L[ℝ] E)) :=
  (J p.1,row (V₀ p.1) (J.comp p.2))

theorem recover_smooth [FiniteDimensional ℝ X] (m : ℕ) :
    ContDiff ℝ m (recover (X := X) J V₀) := by
  apply ContDiff.prodMk (J.contDiff.comp contDiff_fst)
  refine contDiff_clm_apply_iff.mpr fun v => ?_
  simp only [row_apply,ContinuousLinearMap.comp_apply]
  fun_prop

theorem Bunch.projected (h : Bunch a b K S f p y)
    (hj : Position a b S f J V₀) (hv : Partials a b K y (speed f y))
    {z : ℝ × X} (hz : z ∈ interior (strip a b K)) :
    HasFDerivAt (J ∘ Function.uncurry y) (recover J V₀ (first y z.1 z.2)).2 z := by
  have hd := J.hasFDerivAt.comp z (hv.total hz)
  have hm := interior_subset hz
  have he := hj _ hm.1 _ (h.mem hm.1 hm.2)
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [recover,first,row_apply,ContinuousLinearMap.comp_apply,speed,map_add,map_smul,he]

theorem Bunch.eq_seed (h : Bunch a b K S f p y)
    (hj : Position a b S f J V₀) (hv : Partials a b K y (speed f y))
    (hi : T ⊆ interior (strip a b K)) :
    Agree 0 0 T (fun _ => recover J V₀ ∘ Function.uncurry (first y))
      (fun _ => seed (J ∘ Function.uncurry y)) := by
  intro _ _ z hz
  filter_upwards [isOpen_interior.mem_nhds (hi hz)] with z' hz'
  exact Prod.ext rfl (h.projected hj hv hz').fderiv.symm

theorem Bunch.partials (h : Bunch a b K S f p y)
    (hf : ContinuousOn (Function.uncurry f) (strip a b S)) (hd : Active a b K y)
    (hc : ContinuousOn (Function.uncurry (first y)) (strip a b K)) :
    Partials a b K y (speed f y) :=
  ⟨fun _ hx => h.solution _ hx,hd,
    hf.comp (continuousOn_fst.prodMk hc.fst) (fun _ hz => ⟨hz.1,h.inside hz⟩),hc⟩

theorem Data.post [FiniteDimensional ℝ X] {φ : E → V} (hp : Data l K n P p)
    (hk : IsCompact K) (hφ : ContDiff ℝ n φ) :
    Data l K n (fun i => φ ∘ P i) (φ ∘ p) :=
  hp.map (H := ContinuousLinearMap.id ℝ X) hk (fun _ hx => hx)
    (hφ.comp (contDiff_snd (E := X)))

theorem Data.succ {p : X → E} {P : ι → X → E}
    (hp : Data l K 1 P p) (hj : Data l K n (fun i => seed (P i)) (seed p)) :
    Data l K (n+1) P p := by
  obtain ⟨h₀,h₁,h₂,_⟩ := Jets.succ.mp hp
  exact Jets.succ.mpr ⟨h₀,h₁,h₂,hj⟩

theorem Bunch.twice [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (h : Bunch a b K S f p y) (hab : a ≤ b) (hc : IsCompact S) (hs : Convex ℝ S)
    (hK : IsCompact K) (hf : Jets l a b S (n+2+1) F f) (hp : Data l K (n+2) P p)
    (hz : ∀ᶠ i in l, Bunch a b K S (F i) (P i) (Z i))
    (ht : IsCompact T) (hi : T ⊆ interior (strip a b K))
    (hJ : Position a b S f J V₀)
    (h' : ∀ᶠ i in l, Position a b S (F i) J V₀) :
    Data l T 2 (fun i => J ∘ Function.uncurry (Z i)) (J ∘ Function.uncurry y) := by
  have hu := h.joint_first hab hc hs hK hf hp hz ht hi
  obtain ⟨L,hL,hLK,hTL⟩ := angular_margin ht hi
  have hY := h.iterate hab hc hs hK hL hLK hf hp hz
  have hZ := hz.mono fun _ ha => ha.shrink (hLK.trans interior_subset)
  have hB := h.shrink (hLK.trans interior_subset)
  have ht' := hB.joint hc hf.base hZ hY ht hTL
  apply Data.succ (ht'.post ht J.contDiff)
  obtain ⟨_,hr,ha,hb⟩ := Jets.succ.mp hY
  have hC := hB.partials hf.base.ref hr hb.base.ref
  have hW := hu.post ht (recover_smooth (J := J) (V₀ := V₀) 1)
  apply hW.congr (hB.eq_seed hJ hC hTL)
  filter_upwards [hZ,hf.base.app,ha,hb.base.app,h'] with i hi he hi' hh hJ'
  exact hi.eq_seed hJ' (hi.partials he hi' hh) hTL

end Vacuum.Flow
