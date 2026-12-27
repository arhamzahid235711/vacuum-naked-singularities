module

public import Vacuum.Exterior.HeightExtension

/-!
The angular generator in the marking of the actual cut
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

variable {b c : Angular.One} {V : ℝ → Jet}

theorem dia_diff (h : ContDiff ℝ 3 b) (i : Fin 2) :
    ContDiff ℝ 3 (fun r => b (diameter r) i) := by
  have hd : ContDiff ℝ 3 diameter := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [diameter] <;> fun_prop
  exact contDiff_pi.mp (h.comp hd) i

theorem dia_ne {r : ℝ} (hr : r ≠ 0) : diameter r ≠ 0 :=
  fun h => hr (congrFun h 0)

theorem get_zero {s : ℝ} (h : ContDiff ℝ 3 b)
    (hb : ∀ y, y ≠ 0 → b y = drift s V y) : b 0 = 0 := by
  have ha : ∀ i : Fin 2, b 0 i = 0 := by
    intro i
    have he (i : Fin 2) : b (diameter 0) i = b 0 i := by
      rw [show diameter 0 = 0 by ext k;fin_cases k <;> simp [diameter]]
    rw [← he]
    let g := if i = 0 then (fun x => -s*(V x).p) else (fun x => (V x).h)
    apply (diameter_regular (s := s) (g := g) (dia_diff h i) _).val
    intro r hr
    rw [hb _ (dia_ne hr)]
    fin_cases i <;> simp [drift,g,atRadius,diameter]
  exact funext ha

theorem sky_velocity (hb : ContDiff ℝ 3 b) (hc : ContDiff ℝ 3 c)
    (hn : ∀ y, y ≠ 0 → b y = drift 1 V y)
    (hs : ∀ y, y ≠ 0 → c y = drift (-1) V y) :
    ∃ J, Velocity J ∧ b = drift 1 J ∧ c = drift (-1) J ∧
      ∀ x, |x| < 1 → (J x).p = (V x).p ∧ (J x).h = (V x).h := by
  obtain ⟨p,hp,ep⟩ := Latitude.extend (g := fun x => (V x).p) (dia_diff hb 0).neg
    (dia_diff hc 0)
    (fun r hr => by simp only [hn _ (dia_ne hr)];simp [drift,atRadius,diameter])
    (fun r hr => by simp only [hs _ (dia_ne hr)];simp [drift,atRadius,diameter])
  obtain ⟨u,hu,eu⟩ := Latitude.extend (g := fun x => (V x).h) (dia_diff hb 1)
    (dia_diff hc 1)
    (fun r hr => by simp only [hn _ (dia_ne hr)];simp [drift,atRadius,diameter])
    (fun r hr => by simp only [hs _ (dia_ne hr)];simp [drift,atRadius,diameter])
  let I := Icc (-1:ℝ) 1
  let J (x : ℝ) : Jet := ⟨p x,u x,derivWithin p I x,derivWithin u I x⟩
  have hI := uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1)
  have hJ : Velocity J :=
    ⟨fun _ hx => (hp.differentiableOn one_ne_zero _ hx).hasDerivWithinAt,
      fun _ hx => (hu.differentiableOn one_ne_zero _ hx).hasDerivWithinAt,
      hp.continuousOn_derivWithin hI le_rfl,hu.continuousOn_derivWithin hI le_rfl⟩
  have he (x : ℝ) (hx : |x| < 1) : (J x).p = (V x).p ∧ (J x).h = (V x).h :=
    ⟨ep (abs_lt.mp hx),eu (abs_lt.mp hx)⟩
  have hj {s : ℝ} (h : s^2 = 1) {f : Angular.One} (hf : ContDiff ℝ 3 f)
      (hf' : ∀ y, y ≠ 0 → f y = drift s V y) : f = drift s J := by
    funext y
    by_cases hy : y = 0
    · subst y
      rw [get_zero hf hf']
      ext i
      fin_cases i <;> simp [drift]
    obtain ⟨e₁,e₂⟩ := he _ (latitude_strict hy h)
    rw [hf' _ hy]
    simp only [drift,e₁,e₂]
  exact ⟨J,hJ,hj (by norm_num) hb hn,hj (by norm_num) hc hs,he⟩


/-- The geometric shift fixes the two polar values through the regularity
of the actual angular charts. The representative X is used only on the open
meridian. -/
theorem physical {A : Instability.Cut} {q : Zonal.Sky} {X : Zonal.Axial}
    (ha : pull A A id) (h : A.represents q X)
    (hn : ContDiff ℝ 3 (A.b north)) (hs : ContDiff ℝ 3 (A.b south)) :
    ∃ J, Velocity J ∧ A.b north = drift 1 J ∧ A.b south = drift (-1) J ∧
      ∀ x, |x| < 1 → P J x = -X.P (-x) ∧ (J x).h = X.b (-x) := by
  obtain ⟨J,hJ,h₁,h₂,he⟩ := Latitude.sky_velocity hn hs
    (V := roughJet X) (fun _ hy => north_drift h hy) (fun _ hy => south_drift ha h hy)
  refine ⟨J,hJ,h₁,h₂,fun x hx => ⟨?_,(he _ hx).2⟩⟩
  rw [P,(he x hx).1,roughJet,mul_neg,mul_div_cancel₀ _ (Zonal.radius_pos (abs_lt.mp hx)).ne']

theorem valid_cut {A : Instability.Cut} {q : Zonal.Sky} {X : Zonal.Axial} {n : ℕ}
    (ha : A.valid n) (h : A.represents q X) (hn : 3 ≤ n) :
    ∃ J, Velocity J ∧ A.b north = drift 1 J ∧ A.b south = drift (-1) J ∧
      ∀ x, |x| < 1 → P J x = -X.P (-x) ∧ (J x).h = X.b (-x) := by
  have hv (o : Sky) : ContDiff ℝ 3 (A.b o) := contDiff_iff_contDiffAt.mpr
    fun y => (ha.2 o y).2.2.of_le (by exact_mod_cast hn)
  exact physical ha.1 h (hv _) (hv _)

end Latitude
end Vacuum.Exterior
