module

public import Vacuum.Flow.Classical
public import Vacuum.Flow.LocalMap

/-!
# Joint convergence of two lists of derivatives on the same chart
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


def rearrange (p : (E × (X →L[ℝ] E)) × V × (X →L[ℝ] V)) :=
  ((p.1.1,p.2.1),p.1.2.prod p.2.2)

theorem rearrange_smooth : ContDiff ℝ n (rearrange (X := X) (E := E) (V := V)) := by
  let P : ((X →L[ℝ] E) × (X →L[ℝ] V)) ≃L[ℝ] (X →L[ℝ] E × V) :=
    ContinuousLinearMap.prodL ℝ
  exact (contDiff_fst.fst.prodMk contDiff_snd.fst).prodMk
    (P.contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd.snd))

variable {W : ι → ℝ → X → V} {w : ℝ → X → V}

theorem Active.paired (h : Active a b S f) (k : Active a b S w) :
    Active a b S (fun t x => (f t x,w t x)) ∧
    Agree a b S (post rearrange (fun t x => (first f t x,first w t x)))
      (first (fun t x => (f t x,w t x))) := by
  refine ⟨fun t ht x hx => ?_,fun t ht x hx => ?_⟩
  · filter_upwards [h _ ht _ hx,k _ ht _ hx] with y hy hw
    exact hy.prodMk hw
  · filter_upwards [h _ ht _ hx,k _ ht _ hx] with y hy hw
    exact Prod.ext rfl (hy.hasFDerivAt.prodMk hw.hasFDerivAt).fderiv.symm

theorem Jets.pair (h : Jets l a b S n F f) (k : Jets l a b S n W w) (hs : IsCompact S) :
    Jets l a b S n (fun i t x => (F i t x,W i t x)) (fun t x => (f t x,w t x)) := by
  induction n generalizing E V with
  | zero => exact Jets.zero.mpr (h.base.pair k.base)
  | succ n ih =>
    obtain ⟨h₀,hf,hF,h₁⟩ := Jets.succ.mp h
    obtain ⟨k₀,hw,hW,k₁⟩ := Jets.succ.mp k
    have hd := hf.paired hw
    have hu := (ih h₁ k₁).smooth (φ := rearrange) hs (fun _ _ => rearrange_smooth.contDiffAt)
    refine Jets.succ.mpr ⟨h₀.pair k₀,hd.1,?_,hu.congr hd.2 ?_⟩
    · exact (hF.and hW).mono fun _ hi => (hi.1.paired hi.2).1
    · exact (hF.and hW).mono fun _ hi => (hi.1.paired hi.2).2

end Vacuum.Flow
