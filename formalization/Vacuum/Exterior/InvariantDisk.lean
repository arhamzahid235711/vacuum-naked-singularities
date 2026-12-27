module

public import Vacuum.Exterior.Stereographic
public import Mathlib.Analysis.Calculus.DSlope

/-!
The forward invariant disks and their common boundary
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior

namespace Rotation
open Axial Forward Geometry
open InnerProductSpace

variable {J : ℝ → Jet} {δ z s t : ℝ}

def side (z s : ℝ) : Set Label := {x | 0 ≤ s*(lat s x - z)}

theorem side_bound (hs : s^2 = 1) {x : Label} (hx : x ∈ side z s) :
    (1+s*z)/2 ≤ w x := by
  change 0 ≤ s * (s*(2*w x-1) - z) at hx
  rw [mul_sub,← mul_assoc,← sq,hs] at hx
  linarith

theorem pole_margin (hz : |z| < 1) (hs : s^2 = 1) : 0 < 1+s*z := by
  rcases abs_lt.mp hz with ⟨h₁,h₂⟩
  rcases sq_eq_one_iff.mp hs with h|h <;> rw [h] <;> linarith

theorem sup_r2 (x : Label) : ‖x‖^2 ≤ r2 x := by
  have h : ‖x‖ ≤ Real.sqrt (r2 x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    fin_cases i <;> simp [r2] <;> positivity
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (Real.sq_sqrt (by unfold r2; positivity))

theorem r2_sup (x : Label) : r2 x ≤ 2*‖x‖^2 := by
  have h (i : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  simp only [Real.norm_eq_abs,sq_abs] at h
  unfold r2
  linarith [h 0,h 1]

theorem compact_side (hz : |z| < 1) (hs : s^2 = 1) : IsCompact (side z s) := by
  have hm := pole_margin hz hs
  have hc : IsClosed (side z s) := by
    have hw := (w_smooth 0).continuous
    exact isClosed_le continuous_const (by unfold lat; fun_prop)
  apply (isCompact_closedBall (0:Label) (Real.sqrt (8/(1+s*z)))).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  apply (sup_r2 x).trans
  rw [le_div_iff₀ hm]
  have he := mul_le_mul_of_nonneg_right (side_bound hs hx) (by unfold r2; positivity : 0 ≤ 4+r2 x)
  linarith [w_id x]

def ratio (J : ℝ → Jet) (z x : ℝ) :=
  dslope (fun u => (J u).p) z x * radius x

theorem ratio_value (hp : Profile J δ z) (x : ℝ) :
    ratio J z x * (x-z) = (J x).p * radius x := by
  have hm := abs_lt.mp hp.middle
  have hz := (hp.shape z ⟨hm.1.le,hm.2.le⟩).zero rfl
  by_cases he : x = z
  · simp [he,hz]
  rw [ratio,dslope_of_ne _ he,slope_def_field,hz,sub_zero]
  field_simp [sub_ne_zero.mpr he]

theorem ratio_cont (hp : Profile J δ z) :
    ContinuousOn (ratio J z) (Icc (-1:ℝ) 1) := by
  have hm := abs_lt.mp hp.middle
  apply ContinuousOn.mul _ (by unfold radius; fun_prop)
  intro x hx
  by_cases h : x = z
  · subst x
    exact (continuousAt_dslope_same.mpr
      ((hp.hp z hx).hasDerivAt (Icc_mem_nhds hm.1 hm.2)).differentiableAt).continuousWithinAt
  exact (continuousWithinAt_dslope_of_ne h).mpr (hp.hp _ hx).continuousWithinAt


theorem invariant_sign {f : ℝ → ℝ} (hp : Profile J δ z)
    (hr : ∀ a, 0 ≤ a → f a ∈ Icc (-1:ℝ) 1)
    (hf : ∀ a, 0 ≤ a → HasDerivWithinAt f ((J (f a)).p * radius (f a)) (Ici 0) a)
    (hi : 0 ≤ s*(f 0-z)) (ht : 0 ≤ t) : 0 ≤ s*(f t-z) := by
  let A := fun u => ratio J z (f (max u 0))
  have hc : ContinuousOn f (Ici 0) := fun a ha => (hf a ha).continuousWithinAt
  have hA : Continuous A := (ratio_cont hp).comp_continuous
    (hc.comp_continuous (continuous_id.max continuous_const) (fun _ => le_max_right _ _))
      (fun _ => hr _ (le_max_right _ _))
  let w := fun a => Real.exp (-(∫ u in (0:ℝ)..a, A u))
  let g := fun a => w a * (s*(f a-z))
  have hd (a) (ha : a ∈ Ici (0:ℝ)) : HasDerivWithinAt g 0 (Ici 0) a := by
    have hw := (intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 a)
      hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt).neg.exp
    have hh := hw.hasDerivWithinAt.mul (((hf a ha).sub_const z).const_mul s)
    rw [← ratio_value hp,show A a = ratio J z (f a) by simp [A,max_eq_left (mem_Ici.mp ha)]] at hh
    convert! hh using 1
    ring
  have hg : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ => 0) (convex_Ici _)
      (fun a ha => (hd a ha).continuousWithinAt)
      (fun a ha => (hd a (interior_subset ha)).mono interior_subset) (fun _ _ => le_rfl)
  have h₀ : 0 ≤ g 0 := mul_nonneg (Real.exp_pos _).le hi
  exact nonneg_of_mul_nonneg_right (h₀.trans (hg (mem_Ici.mpr le_rfl) ht ht)) (Real.exp_pos _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Label → End E}
  {b : Label → Label} (S : Travel b L)

theorem sky_velocity (hs : s^2 = 1) (hb : b = drift s J) (y : Label) (ht : 0 < t) :
    HasDerivAt (fun u => sky s (S.x u y))
      ((J (height (sky s (S.x t y)))).velocity (sky s (S.x t y))) t := by
  rw [← chart_velocity hs]
  have ha := (S.path y t ht.le).hasDerivAt (Ici_mem_nhds ht)
  subst b
  exact ((sky_smooth 1 s).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ ha

theorem invariant (hs : s^2 = 1) (hp : Profile J δ z) (hb : b = drift s J)
    (t : ℝ) (ht : 0 ≤ t) : MapsTo (S.x t) (side z s) (side z s) := by
  intro y hy
  let f := fun u => height (sky s (S.x u y))
  have hr (u) (_ : 0 ≤ u) : f u ∈ Icc (-1:ℝ) 1 := range (unit_sky hs _)
  have hf (u) (hu : 0 ≤ u) :
      HasDerivWithinAt f ((J (f u)).p * radius (f u)) (Ici 0) u := by
    have ha := (S.path y u hu)
    subst b
    have hd := ((sky_smooth 1 s).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivWithinAt _ ha
    rw [chart_velocity hs] at hd
    have he := (hasDerivWithinAt_const (s := Ici 0) u Axial.axis).inner ℝ hd
    rw [inner_zero_left,add_zero] at he
    change HasDerivWithinAt f ((J (f u)).p * radius (height (sky s (S.x u y)))) (Ici 0) u
    rw [← Jet.height_velocity]
    exact he
  have hi : 0 ≤ s*(f 0-z) := by rw [show f 0 = lat s y by simp [f,S.start,sky_height]]; exact hy
  have he := invariant_sign hp hr hf hi ht
  rw [show f t = lat s (S.x t y) by simp [f,sky_height]] at he
  exact he

end Rotation
end Vacuum.Exterior
