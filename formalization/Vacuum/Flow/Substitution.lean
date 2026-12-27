module

public import Vacuum.Flow.Tandem
public import Vacuum.Clock.Uniform

/-!
# Substitution into a moving family on a compact strip

The value at the substituted point and its derivative both move. The
eventual image condition is on the whole strip, with ambient derivatives
at its boundary.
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

variable {R : ι → ℝ → Y → X} {r : ℝ → Y → X}

def Within (a b : ℝ) (S : Set X) (U : Set Y) (r : ℝ → Y → X) :=
  ∀ t ∈ Icc a b, MapsTo (r t) U S

def extend (r : ℝ → Y → X) (z : ℝ × Y) := (z.1,r z.1 z.2)

omit [NormedSpace ℝ X] [NormedSpace ℝ E] [NormedSpace ℝ Y] in
theorem Base.substitute (h : Base l a b S F f) (k : Base l a b U R r) (hs : IsCompact S)
    (hm : Within a b S U r) (hi : ∀ᶠ i in l, Within a b S U (R i)) :
    Base l a b U (fun i t y => F i t (R i t y)) (fun t y => f t (r t y)) := by
  have mr : MapsTo (extend r) (strip a b U) (strip a b S) :=
    fun _ hz => ⟨hz.1,hm _ hz.1 hz.2⟩
  have mR : ∀ᶠ i in l, MapsTo (extend (R i)) (strip a b U) (strip a b S) :=
    hi.mono fun _ h' _ hz => ⟨hz.1,h' _ hz.1 hz.2⟩
  have ht : TendstoUniformlyOn (fun _ : ι => @Prod.fst ℝ Y) Prod.fst l (strip a b U) :=
    tendstoUniformlyOn_iff.mpr fun _ he => Eventually.of_forall fun _ _ _ => by simpa
  refine ⟨h.ref.comp (continuousOn_fst.prodMk k.ref) mr,?_,
    Clock.compose (isCompact_Icc.prod hs) h.ref h.limit (Band.uniform_pair ht k.limit) mr mR⟩
  filter_upwards [h.app,k.app,mR] with i hf hk mi
  exact hf.comp (continuousOn_fst.prodMk hk) mi


def linked (p : (E × (X →L[ℝ] E)) × X × (Y →L[ℝ] X)) :=
  (p.1.1,p.1.2.comp p.2.2)

theorem Active.substitute (h : Active a b S f) (k : Active a b U r) (hm : Within a b S U r) :
    Active a b U (fun t y => f t (r t y)) ∧
    Agree a b U (post linked (fun t y => (first f t (r t y), first r t y)))
      (first (fun t y => f t (r t y))) := by
  have hh (t : ℝ) (ht : t ∈ Icc a b) (y : Y) (hy : y ∈ U) :
      ∀ᶠ z in 𝓝 y, HasFDerivAt (fun w => f t (r t w))
        ((fderiv ℝ (f t) (r t z)).comp (fderiv ℝ (r t) z)) z := by
    have hd := (k t ht y hy).self_of_nhds
    filter_upwards [k t ht y hy,hd.continuousAt.eventually (h t ht _ (hm _ ht hy))] with z hz ha
    exact ha.hasFDerivAt.comp _ hz.hasFDerivAt
  exact ⟨fun t ht y hy => (hh t ht y hy).mono fun _ hd => hd.differentiableAt,
    fun t ht y hy => (hh t ht y hy).mono fun _ hd => Prod.ext rfl hd.fderiv.symm⟩

theorem Jets.prev (h : Jets l a b S (n+1) F f) (hs : IsCompact S) :
    Jets l a b S n F f :=
  h.lower.smooth (φ := Prod.fst) hs fun _ _ => contDiff_fst.contDiffAt


theorem Jets.substitute (h : Jets l a b S n F f) (k : Jets l a b U n R r) (hs : IsCompact S)
    (hu : IsCompact U) (hm : Within a b S U r) (hi : ∀ᶠ i in l, Within a b S U (R i)) :
    Jets l a b U n (fun i t y => F i t (R i t y)) (fun t y => f t (r t y)) := by
  induction n generalizing E with
  | zero => exact Jets.zero.mpr (h.base.substitute k.base hs hm hi)
  | succ n ih =>
    obtain ⟨h₀,hf,hF,h₁⟩ := Jets.succ.mp h
    obtain ⟨k₀,hr,hR,k₁⟩ := Jets.succ.mp k
    have hd := hf.substitute hr hm
    have hw := (hF.and (hR.and hi)).mono fun _ hp => hp.1.substitute hp.2.1 hp.2.2
    have hh : ContDiff ℝ n (linked (E := E) (X := X) (Y := Y)) :=
      contDiff_fst.fst.prodMk (contDiff_fst.snd.clm_comp contDiff_snd.snd)
    have hp := ((ih h₁ (k.prev hu)).pair k₁ hu).smooth (φ := linked) hu
      (fun _ _ => hh.contDiffAt)
    exact Jets.succ.mpr ⟨h₀.substitute k₀ hs hm hi,hd.1,hw.mono fun _ hj => hj.1,
      hp.congr hd.2 (hw.mono fun _ hj => hj.2)⟩

end Vacuum.Flow
