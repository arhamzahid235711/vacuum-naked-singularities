module

public import Vacuum.Exterior.AreaGap

/-!
Uniform round divergence error from the actual scalar constraint
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

namespace Sample
open Latitude.Slice Incoming
variable {O : Orders} {J : Options O} {i : Prescription} {C : ℝ}

open Vacuum.Exterior.Angular

variable {l : Filter (Sample J i C)} [l.NeBot]

def δ (a : Sample J i C) (j : Bool) := divV (a.g j) (a.I.trace.b (pole j))
def q (a : Sample J i C) (j : Bool) (y : Label) := Latitude.div a.V (lat (sign j) y)

theorem scaled (a : Sample J i C) (j : Bool) (hc : a.I.trace.valid J.K) (y : Label) :
    a.δ j y = a.ε * divV (a.g j) (a.B j) y ∧
    a.q j y = a.ε * divV Instability.round (a.B j) y := by
  have hd := (supplied a.input j).1.differentiable (by have := reserve J;exact_mod_cast
    (by omega : J.K ≠ 0))
  have hb := (supplied a.input j).2.2.1.differentiable (by have := reserve J;exact_mod_cast
    (by omega : J.K ≠ 0))
  have hB : Differentiable ℝ (a.B j) := hb.const_smul a.ε⁻¹
  have hg : ∀ z, (a.g j z).PosDef := fun z => (hc.2 _ z).1
  constructor
  · rw [δ,a.shift,div_scale hg hd hB,Pi.smul_apply,smul_eq_mul]
  have hh : DifferentiableAt ℝ (drift (sign j) a.V) y := a.as_drift j ▸ hb _
  rw [q,← a.flow.round_div (square j) y hh,← a.as_drift,a.shift,
    div_scale positive_round ((round_smooth 1).differentiable one_ne_zero) hB,
    Pi.smul_apply,smul_eq_mul]

namespace Cluster
variable (z : Cluster l) {a : Sample J i C → Label} {y : Label}
include z

theorem gap (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    Tendsto (fun d => (d.δ j (a d) - d.q j (a d))/d.ε^2) l (𝓝 0) := by
  refine (z.area_error j ha).congr' ?_
  filter_upwards [z.cut] with d hc
  obtain ⟨hd,hq⟩ := d.scaled j hc (a d)
  rw [hd,hq,← mul_sub]
  have := d.positive
  field_simp

theorem quadratic (j : Bool) (ha : Tendsto a l (𝓝 y)) :
    Tendsto (fun d => (d.q j (a d) + 4*d.I.κ)/d.ε^2) l
      (𝓝 (Latitude.strain Instability.round (z.B j) y/4)) := by
  have ht := (z.remainder_limit j ha).sub (z.gap j ha)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [z.cut,z.law j ha] with d hc hd
  rw [(d.scaled j hc (a d)).1,hd,d.lapse]
  have := d.positive
  field_simp
  ring
end Cluster

def Pinched (d : Sample J i C) (j : Bool) (y : Label) :=
  |d.δ j y - d.q j y| ≤ d.ε^2/64 ∧
  |d.q j y - (d.ε^2 * (J.S.a (lat (sign j) y))^2/2 - 4*d.I.κ)| ≤ error J.S d.ε

def Cluster.seed (z : Cluster l) :=
  ∃ c : ℝ, ∀ t, |t| < 1 → (z.W t).h = c - Zonal.beta J.S.a t

namespace Cluster
variable {z : Cluster l} (h : z.seed)
include h

theorem source (j : Bool) (y : Label) :
    Latitude.strain Instability.round (z.B j) y / 4 =
      (J.S.a (lat (sign j) y))^2 / 2 := by
  obtain ⟨c,hc⟩ := h
  have he : z.B j = drift (sign j) (seedJet J.S 1 c) := by
    funext x
    rw [z.rotation]
    by_cases hx : x = 0
    · subst x
      ext k;fin_cases k <;> simp [drift,Instability.rotate]
    rw [hc _ (latitude_strict hx (square j))]
    ext k;fin_cases k <;> simp [drift,seedJet,Instability.rotate]
  rw [he,show Instability.round = Latitude.metric (fun y => w y^2) from funext round_eq,
    seed_strain _ _ _ (square j) _ (fun _ => sq_pos_of_pos (w_pos _))
      (((w_smooth 1).pow 2).differentiable one_ne_zero _)]
  ring

theorem moving (j : Bool) {a : Sample J i C → Label} {y : Label}
    (ha : Tendsto a l (𝓝 y)) :
    ∀ᶠ d in l, d.Pinched j (a d) := by
  have hb : Continuous (fun y => J.S.a (lat (sign j) y)^2 / 2) := by
    have := J.S.cutoff.smooth.continuous
    have := (w_smooth 1).continuous
    unfold lat
    fun_prop
  have ht := z.quadratic j ha
  rw [source h] at ht
  have hf := ht.sub (hb.continuousAt.tendsto.comp ha)
  simp only [Function.comp_apply,sub_self] at hf
  filter_upwards [(z.gap j ha).abs.eventually_lt_const (show |(0:ℝ)| < 1/64 by norm_num),
    hf.abs.eventually_lt_const (show |(0:ℝ)| < width J.S/32 by
      rw [abs_zero];exact div_pos (width_pos J.S) (by norm_num))] with d hd he
  have hε := sq_pos_of_pos d.positive
  rw [abs_div,abs_of_pos hε,div_lt_iff₀ hε] at hd
  rw [div_sub' hε.ne',abs_div,abs_of_pos hε,div_lt_iff₀ hε] at he
  refine ⟨by linarith,?_⟩
  unfold error
  convert he.le using 1 <;> congr 1 <;> ring
end Cluster

theorem on_disk {u : Ultrafilter (Sample J i C)} {z : Cluster u.toFilter}
    (h : z.seed) (j : Bool) : ∀ᶠ d in u.toFilter, ∀ y ∈ disk, d.Pinched j y := by
  by_contra hn
  have hf := Ultrafilter.eventually_not.mpr hn
  simp only [not_forall] at hf
  let p := fun (d : Sample J i C) (y : Label) => y ∈ disk ∧ ¬ d.Pinched j y
  have hex : ∀ d, ∃ y, ((∃ x, p d x) → p d y) := by
    intro d
    by_cases hd : ∃ x, p d x
    · exact ⟨hd.choose,fun _ => hd.choose_spec⟩
    exact ⟨0,fun a => (hd a).elim⟩
  choose a ha using hex
  have hb : ∀ᶠ d in u.toFilter, a d ∈ disk ∧ ¬d.Pinched j (a d) :=
    hf.mono fun d hd => ha d (by simpa only [p,exists_prop] using hd)
  obtain ⟨y,_,hy⟩ := ultralimit (f := a) (s := disk) (isCompact_closedBall _ _)
    (hb.mono fun _ hv => hv.1)
  obtain ⟨d,hd,hg⟩ := (hb.and (Cluster.moving h j hy)).exists
  exact hd.2 hg

theorem swap (j : Bool) : sign (!j) = -sign j := by cases j <;> norm_num [sign]
theorem invert {d : Sample J i C} (hc : d.I.trace.valid J.K)
    (j : Bool) {y : Label} (hy : y ≠ 0) : d.δ j y = d.δ (!j) (inversion y) := by
  let A (j : Bool) := front d.I.trace (pole j)
  have hp (j : Bool) (x : Label) : ((A j).g x).PosDef := (hc.2 _ _).1
  have hd (j : Bool) (x : Label) : DifferentiableAt ℝ (A j).g x ∧
      DifferentiableAt ℝ (A j).b x := by
    have hk : (↑J.K : WithTop ℕ∞) ≠ 0 := by
      have := reserve J
      exact_mod_cast (by omega : J.K ≠ 0)
    exact ⟨(hc.2 _ _).2.1.differentiableAt hk,(hc.2 _ _).2.2.differentiableAt hk⟩
  refine Change.Patch.div_eq (φ := inversion) (hp j) (hp (!j)) ⟨inversion_smooth hy _,
    ?_,?_,(hd _ _).1,(hd _ _).1,(hd _ _).2,(hd _ _).2⟩
  · have hm : Change.pulls (d.g true) (d.g false) := fun _ h => (cut_laws hc.1 h).1
    cases j
    · exact (eventually_ne_nhds hy).mono hm.flip
    exact (eventually_ne_nhds hy).mono hm
  filter_upwards [eventually_ne_nhds hy] with x hx
  change fderiv ℝ inversion x (d.I.trace.b (pole j) x) = d.I.trace.b (pole (!j)) (inversion x)
  rw [d.as_drift,d.as_drift,swap,inverted_drift (square j) _ hx]


def Uniform (d : Sample J i C) := ∀ j y, d.Pinched j y

theorem all_angles {u : Ultrafilter (Sample J i C)} {z : Cluster u.toFilter} (h : z.seed) :
    ∀ᶠ d in u.toFilter, d.Uniform := by
  filter_upwards [on_disk h true,on_disk h false,z.cut] with d hn hs hc
  have hd (j : Bool) : ∀ x ∈ disk, d.Pinched j x := by cases j;exact hs;exact hn
  intro j y
  by_cases hy : y ∈ disk
  · exact hd j _ hy
  rw [disk,Metric.mem_closedBall,dist_zero_right,not_le] at hy
  have he := hd (!j) _ (disk_image hy.le)
  have hh : y ≠ 0 := norm_pos_iff.mp (by linarith)
  unfold Pinched q at he ⊢
  rw [swap,inverted_lat hh,← invert hc j hh] at he
  exact he

theorem uniform_defect (h : ∀ (u : Ultrafilter (Sample J i C))
    (z : Cluster u.toFilter), z.seed) :
    ∀ᶠ d : Sample J i C in comap e (𝓝[>] (0:ℝ)), d.Uniform :=
  uniform fun u z => all_angles (h u z)

variable {d : Sample J i C}

theorem Uniform.defect (h : d.Uniform) : Defect J.S d.ε d.I.κ (P d.V) (Latitude.div d.V) := by
  refine d.flow.defect J.width.le d.positive ?_
  intro t ht
  have hr : ∃ j y, lat (sign j) y = t := by
    rcases ht.eq_or_lt with he|hh
    · rcases abs_eq (zero_le_one' ℝ) |>.mp he with rfl|rfl
      · exact ⟨true,0,by norm_num [lat,sign,w,r2]⟩
      exact ⟨false,0,by norm_num [lat,sign,w,r2]⟩
    exact ⟨true,_,degree hh⟩
  obtain ⟨j,y,rfl⟩ := hr
  exact (h j y).2

theorem Uniform.damping (h : d.Uniform) (j : Bool) (y : Label) :
    0 < d.I.κ ∧ d.I.κ ≤ d.ε^2/8 ∧ d.δ j y/2 - 2*d.I.κ ≤ -(d.ε^2/5) :=
  by simpa only [neg_div] using h.defect.signs (abs_le.mpr (lat_range (square j) y)) (h j y).1

theorem Uniform.profile (h : d.Uniform) {β : ℝ} (hw : J.S.γ^2 ≤ β/8) :
    ∃ z, |z| ≤ 1/13 ∧ Profile d.V (β*d.ε^2/4) z :=
  h.defect.profile d.flow hw

end Sample
end Latitude
end Vacuum.Exterior
