module

public import Vacuum.Geometry.SlopeWindow
import Mathlib.Tactic.Positivity

/-! Both directions of the front gradient estimate integrated in
the exact clock. Only the frame gains already used in (D) improve
the term of highest angular order. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc MeasureTheory Filter Set Complex

variable {F G H J : Vec → ℝ} {A B C L : ℝ}

theorem FrontContinuous.add (hf : FrontContinuous F) (hg : FrontContinuous G) :
    FrontContinuous (fun x => F x + G x) :=
  fun _ hv _ hy => (hf _ hv _ hy).add (hg _ hv _ hy)

theorem FrontContinuous.scale (hf : FrontContinuous F) (c : ℝ) :
    FrontContinuous (fun x => c * F x) :=
  fun _ hv _ hy => continuousAt_const.mul (hf _ hv _ hy)

theorem add_cut (hf : FrontContinuous F) (hg : FrontContinuous G) :
    cutMass 0 (fun x => F x + G x) = cutMass 0 F + cutMass 0 G :=
  integral_add hf.finite hg.finite

theorem scale_cut (c : ℝ) (F : Vec → ℝ) :
    cutMass 0 (fun x => c * F x) = c * cutMass 0 F :=
  integral_const_mul _ _

theorem mixed_cut_price (hf : FrontContinuous F) (hg : FrontContinuous G)
    (hh : FrontContinuous H) (hj : FrontContinuous J) (hc : 0 ≤ C)
    (ha : cutMass 0 G ≤ A) (hb : cutMass 0 H ≤ 5 * B^2)
    (he : ∀ v ∈ doubled, ∀ z ∈ disk, let x := place 0 v z
      F x ≤ C*(G x + B^2 * H x + J x)) :
    cutMass 0 F ≤ C*(A+5*B^4+cutMass 0 J) := by
  apply (hf.compare (((hg.add (hh.scale (B^2))).add hj).scale C) he).trans
  rw [scale_cut,add_cut (hg.add (hh.scale (B^2))) hj,add_cut hg (hh.scale (B^2)),scale_cut]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add ha ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by ring))) le_rfl) hc

variable {n k : ℕ}

theorem slope_recovery (ho : k ≤ n) :
    ∃ η C D : ℝ, 0 < η ∧ 0 ≤ C ∧ 0 ≤ D ∧
    ∀ {a b M E f z e B A}, SignedBand a b →
      StepBudget n M E f z (RatioBand.strip a b) e B →
      ClockGain n M E f z (RatioBand.strip a b) A → B^2 ≤ η →
      cutMass 0 (sumSq k (slope z)) ≤ C*(A+5*B^4+cutMass 0 (angularSum k (liftReal f))) ∧
      cutMass 0 (angularSum k (liftReal f)) ≤ D*(A+5*B^4+cutMass 0 (sumSq k (slope z))) := by
  have hc := RatioBand.compact (-1) (1/3)
  have hk := RatioBand.included
  obtain ⟨η,hη,_,he⟩ := tilt_threshold n hc hk
  obtain ⟨C,hC,hd⟩ := (TiltSample.direct ho hc hk).bound
  obtain ⟨D,hD,hi⟩ := (TiltSample.inverse ho hc hk).bound
  refine ⟨η,C,D,hη,hC,hD,?_⟩
  intro a b M E f z e B A hs h ha hb
  let s (x : Vec) (hx : x ∈ RatioBand.strip a b) : TiltSample n RatioBand.full :=
    ⟨x,hs.full hx,f,z,(h.tilted _ hx).shift,(h.tilted _ hx).slope_reg,(h.tilted _ hx).positive,
      (h.tilt_point hs hx).trans h.small,h.tilt_sample hs he hb hx⟩
  have hu (x : Vec) (hx : x ∈ RatioBand.strip a b) :
      (s x hx).common ≤ frontClock n f z x + B^2 * tiltSize n f z x :=
    add_le_add (le_add_of_nonneg_left (sumSq_nonneg ..))
      (mul_le_mul_of_nonneg_right (h.tilt_point hs hx) (tiltSize_nonneg ..))
  constructor
  · apply mixed_cut_price (h.slope_cont hs ho) (h.front_cont hs) (h.tilt_cont hs)
      (h.angle_cont hs ho) hC ha.tilt (h.tilt_cut hs)
    intro v hv y hy
    exact (hd (s _ (hs.front hv hy))).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu _ (hs.front hv hy)) le_rfl) hC)
  apply mixed_cut_price (h.angle_cont hs ho) (h.front_cont hs) (h.tilt_cont hs)
    (h.slope_cont hs ho) hD ha.tilt (h.tilt_cut hs)
  intro v hv y hy
  have hh := hs.front hv hy
  exact (gradient_energy ((h.tilted _ hh).weaken ho).lifted).symm.trans_le
    ((hi (s _ hh)).trans (mul_le_mul_of_nonneg_left (add_le_add (hu _ hh) le_rfl) hD))

end Vacuum.Geometry.Spin.Spherical.Round
