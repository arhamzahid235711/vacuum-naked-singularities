module

public import Vacuum.Exterior.LimitVelocity

/-!
The first variation of angular area is constant along rotations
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

def RingTrace (g : Angular.Two) : Prop :=
  ∀ x y, r2 x = r2 y → (g x).trace = (g y).trace

theorem radial_zero {x : Label} (h : r2 x = 0) : x = 0 :=
  by_contra fun hn => (radial_pos hn).ne' h

theorem trace_formula (G : Screen) (x : Label) {k : ℝ} (hk : k ≠ 0) :
    r2 x * G.trace = k^2 * form G (k⁻¹ • x) (k⁻¹ • x) +
      form G (Instability.rotate x) (Instability.rotate x) := by
  simp only [form,r2,Matrix.trace_fin_two,Fin.sum_univ_two,Instability.rotate,
    Matrix.cons_val_zero,Matrix.cons_val_one,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem north_trace {A : Instability.Cut} {q : Zonal.Sky} {X : Zonal.Axial}
    (h : A.represents q X) : RingTrace (A.g north) := by
  have ht (x : Label) (hx : x ≠ 0) :
      r2 x * (A.g north x).trace =
        (R (-lat 1 x))^2 * q.E (-lat 1 x) + q.G (-lat 1 x) := by
    have ha : -lat 1 x ∈ Zonal.strip := abs_lt.mp (by
      rw [abs_neg];exact latitude_strict hx (by norm_num))
    obtain ⟨φ,hφ⟩ := polar x
    have hh := h _ ha φ
    rw [hφ] at hh
    rw [hh.1,hh.2.2.1]
    exact trace_formula _ _ (Zonal.radius_pos ha).ne'
  intro x y e
  by_cases hx : x = 0
  · subst x
    have hy := radial_zero (x := y) (by rw [← e];simp [r2])
    rw [hy]
  have hy : y ≠ 0 := fun hh => (radial_pos hx).ne' (by rw [e,hh];simp [r2])
  have he : lat 1 x = lat 1 y := by rw [lat,lat,w,w,e]
  apply mul_left_cancel₀ (radial_pos hx).ne'
  rw [ht x hx,e,he,ht y hy]

theorem round_trace : RingTrace Instability.round := by
  intro x y e
  rw [round_eq,round_eq,w,w,e]

theorem round_inverse (y : Label) :
    (Instability.round y)⁻¹ = (w y ^ 2)⁻¹ • (1:Screen) := by
  rw [round_eq]
  exact metric_inverse (a := fun y => w y^2) (x := y) (sq_pos_of_pos (w_pos y))

theorem pull_area {g h : Angular.Two} (hg : Change.pulls g h) (x : Label) (hx : x ≠ 0) :
    (w x ^ 2)⁻¹ * (g x).trace =
      (w (inversion x)^2)⁻¹ * (h (inversion x)).trace := by
  have he : Front.jac inversion x * Instability.round (inversion x) *
      (Front.jac inversion x).transpose = (1:ℝ) • Instability.round x := by
    rw [one_smul]
    exact (round_change _ hx).symm
  have ht := Front.trace_action (h (inversion x)) (positive_round x)
    (positive_round (inversion x)) one_pos he
  rw [hg x hx,Change.matrix,Front.congruence_apply]
  simpa only [round_inverse,Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul] using ht

theorem opposite {g h : Angular.Two} (ha : Change.pulls g h) (hh : RingTrace h) :
    RingTrace g := by
  intro x y e
  by_cases hx : x = 0
  · subst x
    rw [radial_zero (x := y) (by rw [← e];simp [r2])]
  have hy : y ≠ 0 := fun he => (radial_pos hx).ne' (by rw [e,he];simp [r2])
  have hi : r2 (inversion x) = r2 (inversion y) := by rw [inverted_radius hx,inverted_radius hy,e]
  have hw : w x = w y := by rw [w,w,e]
  have hw' : w (inversion x) = w (inversion y) := by rw [w,w,hi]
  apply mul_left_cancel₀ (inv_ne_zero (sq_pos_of_pos (w_pos x)).ne')
  rw [pull_area ha _ hx,hw,pull_area ha _ hy,hw',hh _ _ hi]

theorem axial_area (a : Sample J i C) (j : Bool) : RingTrace (a.H j) := by
  obtain ⟨_,_,hr⟩ := a.input.2.1
  have hg : RingTrace (a.g j) := by
    cases j
    · exact opposite (Change.pulls.flip (f := a.I.trace.g north)
        (g := a.I.trace.g south) (fun _ hy => (cut_laws (trace_pull a.basic.1) hy).1))
        (north_trace hr)
    exact north_trace hr
  intro x y h
  simp only [H,Pi.smul_apply,Pi.sub_apply,Matrix.trace_smul,Matrix.trace_sub,hg _ _ h,
    round_trace _ _ h]

theorem Cluster.area {l : Filter (Sample J i C)} [l.NeBot] (z : Cluster l) (j : Bool) :
    RingTrace (z.H j) := by
  intro x y h
  exact tendsto_nhds_unique (z.jets_H j (tendsto_const_nhds (x := x))).tr.val
    ((z.jets_H j (tendsto_const_nhds (x := y))).tr.val.congr'
      (Eventually.of_forall fun d => (d.axial_area j _ _ h).symm))


def orbit (x : Label) (t : ℝ) := Real.cos t • x + Real.sin t • Instability.rotate x

theorem orbit_r2 (x : Label) (t : ℝ) : r2 (orbit x t) = r2 x := by
  simp [orbit,r2,Instability.rotate]
  linear_combination (x 0^2+x 1^2)*Real.sin_sq_add_cos_sq t

theorem orbit_d (x : Label) : HasDerivAt (orbit x) (Instability.rotate x) 0 := by
  simpa [orbit] using!
    (((Real.hasDerivAt_cos 0).smul_const x).add
     ((Real.hasDerivAt_sin 0).smul_const (Instability.rotate x)))

theorem RingTrace.derivative {g : Angular.Two} (h : RingTrace g)
    {x : Label} (hd : DifferentiableAt ℝ g x) (r : ℝ) :
    (D (r • Instability.rotate x) g x).trace = 0 := by
  have hx : orbit x 0 = x := by simp [orbit]
  have hd' := hd.hasFDerivAt
  rw [← hx] at hd'
  have ht := Sheet.tr.hasFDerivAt.comp_hasDerivAt 0 (hd'.comp_hasDerivAt _ (orbit_d x))
  have he : (Sheet.tr ∘ g ∘ orbit x) = fun _ => (g x).trace := by
    funext t
    rw [Function.comp_apply,Function.comp_apply,Sheet.tr_apply,h _ _ (orbit_r2 x _)]
  rw [he,hx] at ht
  rw [D,map_smul,Matrix.trace_smul,← Sheet.tr_apply,ht.unique (hasDerivAt_const _ _),smul_zero]

theorem rotate_round (x : Label) (r : ℝ) :
    D (r • Instability.rotate x) Instability.round x = 0 := by
  have hd := ((round_smooth 1).differentiable one_ne_zero (orbit x 0)).hasFDerivAt
  have ht := hd.comp_hasDerivAt 0 (orbit_d x)
  have he : Instability.round ∘ orbit x = fun _ => Instability.round x := by
    funext t
    rw [Function.comp_apply,round_eq,round_eq,w,w,orbit_r2]
  rw [he,show orbit x 0 = x by simp [orbit]] at ht
  rw [D,map_smul,ht.unique (hasDerivAt_const _ _),smul_zero]

end Sample
end Latitude
end Vacuum.Exterior
