module

public import Vacuum.Exterior.ForwardOrder

/-!
# The forward angular trajectory and tensor propagator

The right multiplication in the propagator equation is essential.
A terminal tensor is evaluated at the forward image and pulled back
to the starting point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Metric
open scoped NNReal

namespace Forward
open Vacuum.Flow

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev End (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def lifted (b : X → X) (L : X → End E) (z : X × End E) : X × End E :=
  (b z.1, z.2.comp (L z.1))

structure Travel (b : X → X) (L : X → End E) where
  x : ℝ → X → X
  P : ℝ → X → End E
  start : ∀ y, x 0 y = y
  initial : ∀ y, P 0 y = 1
  path : ∀ y, Evolves (fun _ => b) (fun t => x t y)
  action : ∀ y, Evolves (fun t (A : End E) => A.comp (L (x t y))) (fun t => P t y)

namespace Travel
variable {b : X → X} {L : X → End E}

theorem nonempty [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] {K : ℝ≥0}
    (hb : LipschitzWith K b) (hL : Continuous L) : Nonempty (Travel b L) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  choose x h₀ h₁ using angular hb
  have ex (y : X) : ∃ u, u 0 = (1 : End E) ∧
      Evolves (fun t (A : End E) => A.comp (L (x y t))) u := by
    have hc : ContinuousOn (x y) (Ici 0) :=
      fun t ht => (h₁ y t ht).continuousWithinAt
    let R := (ContinuousLinearMap.compL ℝ E E E).flip
    exact linear (fun t => R (L (x y t)))
      (R.continuous.comp_continuousOn (hL.comp_continuousOn hc)) 1
  choose P hi hd using ex
  exact ⟨⟨fun t y => x y t,fun t y => P y t,h₀,hi,h₁,hd⟩⟩


variable (S : Travel b L)

def pair (t : ℝ) (y : X) := (S.x t y, S.P t y)
def apply (f : X → E) (t : ℝ) (y : X) := S.P t y (f (S.x t y))

theorem pair_zero (x : X) : S.pair 0 x = (x,1) := Prod.ext (S.start x) (S.initial x)

theorem pair_flow (y : X) : Evolves (fun _ => lifted b L) (fun t => S.pair t y) :=
  fun t ht => (S.path y t ht).prodMk (S.action y t ht)

theorem smooth_lift {n : ℕ} (hb : ContDiff ℝ n b) (hL : ContDiff ℝ n L) :
    ContDiff ℝ n (lifted b L) :=
  (hb.comp contDiff_fst).prodMk (contDiff_snd.clm_comp (hL.comp contDiff_fst))

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

theorem smooth {n : ℕ} (hb : ContDiff ℝ (n+1:ℕ) b) (hL : ContDiff ℝ (n+1:ℕ) L)
    {f : X → E} (hf : ContDiff ℝ n f) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ n (S.apply f t) := by
  have ha := regular (smooth_lift hb hL) (contDiff_id.prodMk contDiff_const)
    S.pair_zero S.pair_flow ht
  exact ha.snd.clm_apply (hf.comp ha.fst)

theorem smooth_joint {n : ℕ} (hb : ContDiff ℝ (n+1:ℕ) b) (hL : ContDiff ℝ (n+1:ℕ) L)
    {f : X → E} (hf : ContDiff ℝ n f) {z : ℝ × X} (hz : 0 < z.1) :
    ContDiffAt ℝ n (Function.uncurry (S.apply f)) z := by
  have ha := joint (smooth_lift hb hL) (contDiff_id.prodMk contDiff_const)
    S.pair_zero S.pair_flow (z := z) hz
  exact ha.snd.clm_apply (hf.contDiffAt.comp z ha.fst)


theorem pair_add (hb : ContDiff ℝ 1 b) (hL : ContDiff ℝ 1 L) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (y : X) :
    S.pair (s+t) y = (S.x t (S.x s y),(S.P s y).comp (S.P t (S.x s y))) := by
  let z := S.x s y
  let V (u : ℝ) := (S.x u z,(S.P s y).comp (S.P u z))
  have hd : Evolves (fun _ => lifted b L) V := by
    intro r hr
    let A := ContinuousLinearMap.compL ℝ E E E (S.P s y)
    exact (S.path z r hr).prodMk
      (A.hasFDerivAt.comp_hasDerivWithinAt r (S.action z r hr))
  apply Evolves.unique (smooth_lift hb hL) ((S.pair_flow y).add hs) hd _ ht
  rw [add_zero,show V 0 = (z,S.P s y) by unfold V; rw [S.start,S.initial];rfl]
  rfl

theorem semigroup (hb : ContDiff ℝ 1 b) (hL : ContDiff ℝ 1 L) (f : X → E)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : X) :
    S.apply f (s+t) y = S.apply (S.apply f t) s y := by
  have he := congrArg (fun z : X × End E => z.2 (f z.1)) (S.pair_add hb hL hs ht y)
  exact he

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
theorem zero (f : X → E) (y : X) : S.apply f 0 y = f y := by
  rw [apply,S.start,S.initial]
  rfl

def generator (b : X → X) (L : X → End E) (f : X → E) (y : X) :=
  L y (f y) + fderiv ℝ f y (b y)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
theorem time_deriv {f : X → E} (hf : Differentiable ℝ f)
    {t : ℝ} (ht : 0 ≤ t) (y : X) :
    HasDerivWithinAt (fun s => S.apply f s y) (S.apply (generator b L f) t y) (Ici 0) t := by
  have hd := (hf _).hasFDerivAt.comp_hasDerivWithinAt t (S.path y t ht)
  have he := (S.action y t ht).clm_apply hd
  simpa only [apply,generator,map_add,Function.comp_apply,ContinuousLinearMap.comp_apply] using! he


theorem intertwine (hb : ContDiff ℝ (2:ℕ) b) (hL : ContDiff ℝ (2:ℕ) L)
    {f : X → E} (hf : ContDiff ℝ (1:ℕ) f) {t : ℝ} (ht : 0 ≤ t) (y : X) :
    S.apply (generator b L f) t y = generator b L (S.apply f t) y := by
  have hw := (S.smooth (n := 1) hb hL hf ht).differentiable (by simp)
  have ha := S.time_deriv hw (t := 0) le_rfl y
  rw [S.zero] at ha
  have hb' : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hL' : ContDiff ℝ 1 L := hL.of_le (by norm_num)
  have hd : HasDerivWithinAt (fun s => S.apply f (s+t) y)
      (generator b L (S.apply f t) y) (Ici 0) 0 :=
    ha.congr (fun s hs => S.semigroup hb' hL' f hs ht y) (S.semigroup hb' hL' f le_rfl ht y)
  have hp : MapsTo (fun s => s+t) (Ici 0) (Ici 0) := fun _ hs => add_nonneg hs ht
  have hc := (S.time_deriv (hf.differentiable (by simp)) ht y).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).add_const t).hasDerivWithinAt hp (zero_add t).symm
  rw [one_smul] at hc
  have h₀ := uniqueDiffWithinAt_Ici (0:ℝ)
  exact (hc.derivWithin h₀).symm.trans (hd.derivWithin h₀)

end Travel
end Forward
end Vacuum.Exterior
