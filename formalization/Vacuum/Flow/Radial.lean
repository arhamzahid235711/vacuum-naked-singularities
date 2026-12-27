module

public import Vacuum.Flow.Average
public import Vacuum.Flow.Slide
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Division at a regular vertex

Integrating the first derivative in the affine variable removes the
apparent pole without ever dividing an error estimate by the radius.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

variable {ι : Type*} {l : Filter ι} {X Y E V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}

open MeasureTheory

variable {D K : Set (ℝ × X)} {P : ι → ℝ × X → E} {p : ℝ × X → E}

def slide (t : ℝ) (z : ℝ × X) := (t * z.1,z.2)
def radial (p : ℝ × X → E) (t : ℝ) (z : ℝ × X) :=
  fderiv ℝ p (slide t z) (1,(0 : X))

def quotientField (p : ℝ × X → E) := average (radial p)

def Star (D : Set (ℝ × X)) := ∀ t ∈ Icc (0:ℝ) 1, MapsTo (slide t) D D

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem star_box (ha : a ≤ 0) (hb : 0 ≤ b) : Star (Icc a b ×ˢ S) := by
  intro t ht z hz
  rcases ht with ⟨hl,hh⟩
  rcases hz with ⟨⟨hx,hy⟩,hs⟩
  refine ⟨⟨?_,?_⟩,hs⟩
  · exact (le_mul_of_le_one_left ha hh).trans (mul_le_mul_of_nonneg_left hx hl)
  · exact (mul_le_mul_of_nonneg_left hy hl).trans (mul_le_of_le_one_left hb hh)


theorem slide_jets (hd : IsCompact D) :
    Jets l 0 1 D n (fun _ => slide) slide := by
  have ht : Jets l 0 1 D n (fun _ t _ => t) (fun t _ => t) :=
    Jets.onlyTime continuousOn_id
  have hh : Data l D n (fun _ => id) id := Data.static (fun _ _ => contDiffAt_id)
  exact (ht.pair hh.asJets hd).smooth (φ := fun z => (z.1*z.2.1,z.2.2)) hd
    fun _ _ => (contDiff_fst.mul contDiff_snd.fst |>.prodMk contDiff_snd.snd).contDiffAt

theorem Data.radial_jets (h : Data l D (n+1) P p) (hd : IsCompact D) (hm : Star D) :
    Jets l 0 1 D n (fun i => radial (P i)) (radial p) := by
  have hk := (h.derivativeOn hd).asJets.substitute (slide_jets hd) hd hd
    hm (Eventually.of_forall fun _ => hm)
  exact hk.smooth (φ := fun T => T (1,0)) hd fun _ _ =>
    (contDiff_id.clm_apply contDiff_const).contDiffAt

theorem Data.quotient [CompleteSpace E] (h : Data l D (n+1) P p) (hd : IsCompact D)
    (hm : Star D) (hk : K ⊆ interior D) :
    Data l K n (fun i => quotientField (P i)) (quotientField p) :=
  (h.radial_jets hd hm).averaged hd hk


variable [CompleteSpace E]

theorem quotient_at_vertex (p : ℝ × X → E) (x : X) :
    quotientField p (0,x) = (fderiv ℝ p (0,x)) (1,0) := by
  simp [quotientField,average,radial,slide,
    Real.volume_real_Icc]

theorem radial_identity (hm : Star D) (hd : ∀ z ∈ D, DifferentiableAt ℝ p z)
    (hc : ContinuousOn (fderiv ℝ p) D) {z : ℝ × X} (hz : z ∈ D) :
    z.1 • quotientField p z = p z - p (0,z.2) := by
  have ht : MapsTo (fun t => slide t z) (Icc (0:ℝ) 1) D :=
    fun t h => hm t h hz
  have hr : ContinuousOn (fun t => radial p t z) (Icc (0:ℝ) 1) :=
    (hc.comp ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const) ht).clm_apply
      continuousOn_const
  have h : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s => p (slide s z)) (z.1 • radial p t z) t := by
    rw [uIcc_of_le zero_le_one]
    intro t h
    have hs : HasDerivAt (fun s => slide s z) (z.1 • ((1:ℝ),(0:X))) t := by
      simpa [slide] using (((hasDerivAt_id' t).mul_const z.1).prodMk (hasDerivAt_const t z.2))
    simpa only [map_smul,Function.comp_def,radial] using (hd _ (ht h)).hasFDerivAt.comp_hasDerivAt t hs
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuousOn_const.smul hr).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_smul] at hf
  simpa only [quotientField,average,slide,one_mul,zero_mul] using hf

end Vacuum.Flow
