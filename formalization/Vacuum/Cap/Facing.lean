module

public import Vacuum.Cap.FringeLimits

/-!
# Continuous limiting profiles on the entire closed working set

The high estimates give an open crossing chart at each interior
point of the front. At its angular edges and end cuts we use only
the relative estimate and convergence in the ordinary charts.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

structure Facing (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ) : Prop where
  center : ∀ x ∈ Base.center, x 0 = 0 → ∀ t j, Settled true k (observable M E t j) x
  relative : ∀ t j w, Admits true k w →
    Fringe.Relative (fun n => jet w (observable M E t j n))

variable {M : ℕ → Lorentz} {E : ℕ → Tetrad} {k m : ℕ} {x : Vec} {y : ℕ → Vec}
    {L : Lorentz} {A : Tetrad} {a b B : ℝ} {w : List Slot} {U : Set Vec}

theorem inner_zone (ha : a < 0) (hb : 0 < b)
    (hx : x ∈ Base.center) (hu : x 0 = 0) : x ∈ zone a b := by
  have hv := (continuous_apply (A:=fun _ : Slot => ℝ) 1).continuousAt (x := x)
  have ht := (continuous_apply (A:=fun _ : Slot => ℝ) 0).continuousAt (x := x)
  have hr := ht.div hv (show x 1 ≠ 0 by linarith [hx.1.1])
  have he : x 0/x 1 ∈ Ioo a b := by rw [hu,zero_div]; exact ⟨ha,hb⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Base.open_center.eventually_mem hx,hr.eventually
    (isOpen_Ioo.eventually_mem he)] with z hz hh
  exact RatioBand.strip_iff.mpr ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hh,
    Ioo_subset_Icc_self hz.2.1,Ioo_subset_Icc_self hz.2.2⟩

theorem facing {σ : ℕ → ℕ} (h : AnnularTail M E a b B m (k+2)) (hb : 1/5 ≤ b)
    (hσ : StrictMono σ) (hp : Crossed (M ∘ σ) (E ∘ σ) (k+2) (zone a b)) :
    Facing (M ∘ σ) (E ∘ σ) k := by
  constructor
  · intro z hz hu
    exact (hp.reduce (U:=zone a b) (subset_refl _) (show k ≤ k+2 by omega)).traces _
      (inner_zone (by linarith [h.lower]) (by linarith) hz hu)
  intro t j v hv
  exact (Fringe.modulus h hb t (part j) (w:=v)
    ⟨hv.1.trans (by omega),hv.2⟩).subseq hσ

variable (h : Facing M E k) (g : Scope M E k U L A)
include h g

theorem Facing.cauchy (t : U1) (j : Bool) (hw : Admits true k w) (hx : x ∈ working) :
    CauchySeq (fun n => jet w (observable M E t j n) x) := by
  by_cases hu : x 0 = 0
  · exact (h.relative t j _ hw).cauchy
      (fun z hz hu => ((h.center z hz hu t j).values hw).cauchySeq) hx hu
  exact ((((g.realized.point (g.zone _ hx hu)).observed t).linear (part j)).real_jets w
    hw.1).cauchySeq

theorem Facing.moving (t : U1) (j : Bool) (hw : Admits true k w) (hx : x ∈ working)
    (hy : Tendsto y atTop (𝓝 x)) (he : ∀ᶠ n in atTop, y n ∈ working) :
    Tendsto (fun n => jet w (observable M E t j n) (y n)) atTop
      (𝓝 (profileAt (observable M E t j) w x)) := by
  by_cases hu : x 0 = 0
  · exact (h.relative t j _ hw).moving hx hu (h.cauchy g t j hw hx) hy he
  have hp := g.zone _ hx hu
  have hc := (((g.realized.point hp).observed t).linear (part j)).real_jets w hw.1
  change Tendsto _ atTop (𝓝 (limUnder atTop _))
  simp only [observable,Function.comp_def,hc.limUnder_eq]
  exact (((g.realized.moving _ hp y hy).observed t).linear (part j)).real_jets w hw.1

theorem Facing.scalar (t : U1) (j : Bool) (hw : Admits true k w) :
    ContinuousOn (profileAt (observable M E t j) w) working := by
  intro z hz
  by_cases hu : z 0 = 0
  · exact (h.relative t j _ hw).continuous hz hu fun _ h' => h.cauchy g t j hw h'
  have hp := g.zone _ hz hu
  have hc := ((g.realized.point hp).observed t).linear (part j)
  have hr := (jet_regular (m:=0) w hc.target (by simpa using hw.1)).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply hr.congr
  have ho : IsOpen U := g.realized.domain ▸ L.isOpen
  filter_upwards [ho.eventually_mem hp] with p hh
  exact ((((g.realized.point hh).observed t).linear (part j)).real_jets w hw.1).limUnder_eq.symm

theorem Facing.continuous (t : U1) (hw : Admits true k w) :
    ContinuousOn (traceJet M E t w) working := by
  intro z hz
  have he (a b : ℝ) : (a:ℂ) + b * Complex.I = ⟨a,b⟩ := Complex.re_add_im ⟨a,b⟩
  simpa only [ContinuousWithinAt,traceJet,Function.comp_def,Complex.equivRealProdCLM_symm_apply,he]
    using! Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp
      (((h.scalar g t false hw z hz).tendsto).prodMk_nhds
        (h.scalar g t true hw z hz).tendsto)

end Vacuum.Cap
