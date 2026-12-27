module

public import Vacuum.Geometry.RatioLabels
public import Vacuum.Geometry.CollarMajor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-sided estimate of the physical Gauss input on the outer
ray cut. The true cutoff and chart Jacobian are kept. The right
hand side is uniform over all signed top cuts. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

variable {M N : Lorentz} {E F : Tetrad} {f g : Vec → ℝ} {z w : Slopes}
  {n : ℕ} {e a b t A B η : ℝ} {x : Vec}

theorem window_cont (h : Window n M N E F a b) (C : Cutoff) (τ : Covec)
    (ht : t ∈ Icc a b) :
    ContinuousOn (faceValue n C M E τ ∘ atRatio t) wide := by
  have hm := M.volumeContinuous h.front.domain
  have hf := τ.continuous.comp_continuousOn
    (partition_continuous.continuousOn.smul (h.front.hierarchy_cont C))
  exact (hm.mul hf).comp (atRatio_cont t).continuousOn (fun _ hy => wide_at ht hy)

theorem cover_flux {P Q : Vec → ℝ} {D : ℝ} (hD : 1 ≤ D)
    (hd : ∀ x ∈ window (-1) (1/3) ∩ Round.collar, |(fderiv ℝ changeChart x).det| ≤ D)
    (h : Window n M N E F a b) (ha : -1 ≤ a) (hb : b ≤ 1/3)
    (C : Cutoff) (ht : t ∈ Icc a b)
    (hp : ContinuousOn P (RatioBand.strip a b)) (hq : ContinuousOn Q (RatioBand.strip a b))
    (hp' : ∀ x, 0 ≤ P x) (hq' : ∀ x, 0 ≤ Q x)
    (h₁ : ∀ x ∈ RatioBand.strip a b, x 0/x 1 = t →
      M.volumeDensity x * sloped t (hierarchy n C M E x) ≤ P x)
    (h₂ : ∀ x ∈ RatioBand.strip a b, x 0/x 1 = t →
      N.volumeDensity x * sloped t (hierarchy n C N F x) ≤ Q x) (r s : ℝ) :
    Wedge.ratio.face M (localize (hierarchy n C M E)) (Round.base r) (top s) 0 t ≤
      D*(cutMass t P + 64*cutMass t Q) := by
  have hD' := zero_le_one.trans hD
  have hs (p : RayLabels) (hv : p.1 ∈ doubled) :
      (atRatio t p) 0 / (atRatio t p) 1 = t :=
    mul_div_cancel_right₀ _ (zero_lt_one.trans_le hv.1).ne'
  rw [ratio_face]
  apply le_trans (wide_enlarge (window_cont h C (sloped t) ht)
    ((cut_cont ht hp).const_mul D) ((cut_cont ht hq).const_mul D)
    (fun _ _ => mul_nonneg hD' (hq' _)) ?_ ?_)
  · simp only [Function.comp_apply,cutMass,integral_const_mul]
    exact le_of_eq (by ring)
  · intro p hy
    have hc := h₁ _ (atRatio_mem ht hy) (hs _ hy.1)
    have hm := partition_range (atRatio t p)
    have hh := (mul_le_mul_of_nonneg_left hc hm.1).trans
      (mul_le_mul_of_nonneg_right (hm.2.trans hD) (hp' _))
    simpa only [Function.comp_apply,faceValue,localize,map_smul,smul_eq_mul,mul_left_comm] using hh
  intro p hy hz
  have he : changeChart (atRatio t p) = atRatio t (p.1,invert p.2) := by
    rw [change_apply,atRatio,angle_place]
    rfl
  apply cover_bound (axial_slope t) hD hd h ha hb C (hq' _) (wide_at ht hy)
  · intro h'
    apply False.elim
    apply hz
    change angles (atRatio t p) ∈ disk at h'
    simpa only [atRatio,angle_place] using h'
  intro hx
  have hx' := h₂ _ hx (by rw [change_u,change_v]; exact hs _ hy.1)
  rw [he] at hx' ⊢
  exact hx'

theorem outer_flux (hn : 6 ≤ n) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ {M N E F f g z w a b e B η},
      StepBudget n M E f z (RatioBand.strip a b) e B →
      StepBudget n N F g w (RatioBand.strip a b) e B →
      SignedBand a b → Window n M N E F a b →
      Outer n M E f z a η → Outer n N F g w a η →
      η ≤ 1 → 0 ≤ B → B ≤ δ → ∀ (C : Cutoff) (t : ℝ),
      Wedge.ratio.face M (localize (hierarchy n C M E)) (Round.base a) (top t) 0 a ≤
        K*(η^2+B^4) := by
  obtain ⟨δ,D,hδ,hD,hd⟩ := outer_point hn
  obtain ⟨A,hA,ha⟩ := outer_cut (n:=n) (by omega)
  obtain ⟨J,hJ,hj⟩ := collar_jacobian
  have hJ' := zero_le_one.trans hJ
  refine ⟨δ,J*65*D*A,hδ,by positivity,?_⟩
  intro M N E F f g z w a b e B η h l hs hw ho hu he hB hb C t
  apply le_trans (cover_flux hJ hj hw hs.first hs.last C (left_mem_Icc.mpr hs.strict.le)
    ((major_cont h.toSmoothPiece).const_mul D) ((major_cont l.toSmoothPiece).const_mul D)
    (fun _ => mul_nonneg hD (major_nonneg ..)) (fun _ => mul_nonneg hD (major_nonneg ..))
    (fun x hx hr => hd h.toRayBudget hs hB hb x hx hr C)
    (fun x hx hr => hd l.toRayBudget hs hB hb x hx hr C) a t)
  have hi := ha h hs ho he
  have hk := ha l hs hu he
  unfold cutMass at hi hk ⊢
  rw [integral_const_mul,integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hi hD) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk hD) (by norm_num : (0:ℝ) ≤ 64))) hJ')
  exact le_of_eq (by ring)

end Vacuum.Geometry.Spin.Spherical.Launch
