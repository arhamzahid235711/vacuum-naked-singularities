module

public import Vacuum.Geometry.FrontGerm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All differentiated sources for G5 and G6 at full order,
including the genuine shear derivative, curvature and torsion
terms. A is the new squared linear cost, B is the old size. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front.Piece

open Calc Shell Filter Set Complex
open scoped Topology ComplexConjugate

variable {n : ℕ} {F : Piece n → Scalar}

theorem reduced_smooth (q : Piece n) (p : ℕ) {f : Scalar} (hf : WordBand (n+1) f) :
    FrontSmooth n (reduced p q.E f) :=
  fun _ hv y hy => reduced_reg p (inside (valid hv _ hy))
    (((q.gauge.regular _ hv y).tetrad 1).of_le (Nat.cast_le.mpr (by omega))) (hf _ hv y)

theorem lapse_old (n : ℕ) : Old (fun q : Piece n => lapse q.M q.E) := by
  have ha := long_old n
  apply ((ha.add ha.cnj).scale (-(1/2))).eq
  intro q x
  apply Complex.ext <;> simp [longitudinal,lapse,liftReal,kappa]
  ring

theorem lapse_new (n : ℕ) : Small (fun q : Piece n => lapse q.M q.E) := by
  apply Priced.by_mass (lapse_old n).reg
  intro q
  refine le_trans ?_ q.new_ge
  apply attained_cut q.band.strict q.band.zero _ q.clock
  exact fun y hy => sumSq_cont ((lapse_reg (q.gauge.ray.reserve hy)).of_le
    (Nat.cast_le.mpr (Nat.le_succ n)))

theorem wave_new (n : ℕ) (i : Fin 5) (hi : i = 3 ∨ i = 4) :
    Small (fun (q : Piece n) x => W q.M q.E x i) := by
  apply Priced.by_mass
  · exact fun q _ hv y _ => (contDiffAt_pi.mp (q.gauge.regular _ hv y).W_reg i).of_le
      (Nat.cast_le.mpr (by omega))
  intro q
  apply le_trans _ q.new_ge
  rcases hi with rfl|rfl
  · exact q.third
  · exact q.fourth

theorem total_unit (n : ℕ) : UnitSize (fun (q : Piece n) x =>
    expansion q.M q.E x + reciprocal x) :=
  (unit (expansion_old n)).add (Priced.fixed n reciprocal_coeff)

theorem differentiated_shear (n : ℕ) {i : Slot} (hi : Horizontal i) :
    Old (fun q : Piece n => du i (shear q.M q.E)) := by
  have hr (q : Piece n) := q.gauge.fields.2.1.smooth
  apply Priced.by_mass (fun q => (hr q).direction i)
  intro q
  have ha (y : Vec) (hy : y ∈ RatioBand.strip q.a q.b) :=
    cbar_reg (q.gauge.ray.reserve hy)
  have he := attained_cut q.band.strict q.band.zero (fun y hy => angular_cont (ha y hy)) q.angular
  refine le_trans ?_ he
  apply ((hr q).direction i).finite.compare
    (show FrontContinuous (angularSum n (Cbar q.M q.E)) from
      fun _ hv _ hz => angular_cont (ha _ (q.band.front hv hz)))
  intro v hv z hz
  rw [← angularSum_cnj (ha _ (q.band.front hv hz)),← shearL_eq]
  rcases hi with rfl|rfl
  · exact le_add_of_nonneg_right (sumSq_nonneg ..)
  · exact le_add_of_nonneg_left (sumSq_nonneg ..)

theorem angular_new (hn : 6 ≤ n) :
    Small (fun q : Piece n => angularLoad q.M q.E) := by
  have hh := shear_old n
  have ha (i : Slot) (hi : Horizontal i) :
      Small (fun q : Piece n => shearPart i q.M q.E) := by
    have hd := differentiated_shear n hi
    exact ((quadratic hd hh.cnj hn).add (quadratic hh hd.cnj hn)).scale 2
  exact (bounded (screen_unit n 2) (ha 2 (.inl rfl)) hn).add
    (bounded (screen_unit n 3) (ha 3 (.inr rfl)) hn)

theorem trace_gain (hn : 6 ≤ n) :
    Small (fun q : Piece n => reduced 1 q.E (expansion q.M q.E)) := by
  have hl := ((lapse_new n).mul (total_unit n) hn).mono
    (b:=new) (fun _ => (mul_one _).le)
  have ht := expansion_old n
  have hs := shear_old n
  apply ((hl.sub (quadratic ht ht hn)).sub (quadratic hs hs.cnj hn)).congr
    (fun q => reduced_smooth q _ q.gauge.fields.1)
  intro q _ hv _ hz
  filter_upwards [q.regular_near hv hz] with y hh h₀
  obtain ⟨h,r,h₁,_⟩ := hh h₀
  exact (expansion_equation h q.gauge.ray.vacuum r.patch_mem h₁).symm

theorem shear_gain (hn : 6 ≤ n) :
    Small (fun q : Piece n => reduced 1 q.E (shear q.M q.E)) := by
  have h₀ := ((lapse_old n).sub ((expansion_old n).scale 2)).sub ((rotation_old n).scale (2*I))
  apply ((quadratic h₀ (shear_old n) hn).sub (wave_new n 4 (.inr rfl)).cnj).congr
    (fun q => reduced_smooth q _ q.gauge.fields.2.1)
  intro q _ hv _ hz
  filter_upwards [q.regular_near hv hz] with y hh h₀
  obtain ⟨h,_,h₁,_⟩ := hh h₀
  exact (shear_equation h q.gauge.ray.vacuum h₁).symm

theorem gradient_gain (hn : 6 ≤ n) :
    Small (fun q : Piece n => reduced 2 q.E (gradient q.M q.E)) := by
  have h₀ := ((lapse_old n).sub ((expansion_old n).scale 3)).sub ((rotation_old n).scale I)
  have hs := shear_old n
  have ht := (total_unit n).scale 2
  have hb := boost_old n
  have hg := gradient_old n
  have h₁ := ((quadratic h₀ hg hn).sub (quadratic hs hg.cnj hn)).sub (angular_new hn)
  have h₂ := bounded ht (quadratic hs hb.cnj hn) hn
  have h₃ := (((quadratic hs hs.cnj hn).mul (unit hb) hn).mono
    (b:=new) (fun _ => (mul_one _).le)).scale 2
  have h₄ := bounded ht (wave_new n 3 (.inl rfl)).cnj hn
  have hh : Small (fun q : Piece n => load q.M q.E) := ((h₁.sub h₂).sub h₃).sub h₄
  exact hh.congr (fun q => reduced_smooth q _ q.gauge.fields.2.2)
    (fun q _ hv _ hz => q.load_identity hv hz)

end Vacuum.Geometry.Spin.Spherical.Round.Front.Piece
