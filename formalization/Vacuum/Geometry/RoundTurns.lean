module

public import Vacuum.Geometry.RoundTwoTiles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Rotations on the full coordinate patch. The temporal directions
commute exactly with the spin operators, including at u=0.
Conversely each ordinary angular coordinate derivative is a
smooth linear combination of spin rotations with no zero-order
remainder. This last assertion uses the vertical rotation.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology ContDiff

def ax (b : Direction) (x : Vec) : ℂ := ↑(X b (angles x))

def ay (b : Direction) (x : Vec) : ℂ := ↑(Y b (angles x))

def az (b : Direction) (m : ℝ) (x : Vec) : ℂ := m * I * phase b (angles x)

def turn (b : Direction) (m : ℝ) (f : Scalar) (x : Vec) :=
  ax b x * du 2 f x + ay b x * du 3 f x + az b m x * f x

def turns : List Direction → ℝ → Scalar → Scalar
  | [], _, f => f
  | b::J, m, f => turn b m (turns J m f)

variable {x : Vec} {f : Scalar} {u v : ℝ} {z : Point} {n k : ℕ}
    {J : List Direction} {i : Slot}

theorem frozen_angles (g : Point → ℂ) (h : Differentiable ℝ g) :
    Frozen (g ∘ angles) := by
  refine ⟨fun x => (h _).comp x angles.differentiableAt,?_⟩
  intro i hi x
  rw [du,D_comp _ (h _) angles.differentiableAt]
  have he : D (conormal i x) angles x = 0 := by
    rw [D,ContinuousLinearMap.fderiv]
    funext j
    rcases hi with rfl|rfl <;> fin_cases j <;> simp [conormal,angles]
  rw [he,D,map_zero]

theorem turn_frozen (b : Direction) (m : ℝ) : Frozen (ax b) ∧ Frozen (ay b) ∧ Frozen (az b m) :=
  ⟨frozen_angles (ofRealCLM ∘ X b) fun _ =>
      ofRealCLM.differentiableAt.comp _ ((X_regular _ _ 1).differentiableAt one_ne_zero),
   frozen_angles (ofRealCLM ∘ Y b) fun _ =>
      ofRealCLM.differentiableAt.comp _ ((Y_regular _ _ 1).differentiableAt one_ne_zero),
   (Frozen.const _).mul <| frozen_angles (ofRealCLM ∘ phase b) fun _ =>
      ofRealCLM.differentiableAt.comp _ ((phase_regular _ _ 1).differentiableAt one_ne_zero)⟩

theorem turn_coeff (b : Direction) (m : ℝ) (x : Vec) (k : WithTop ℕ∞) :
    ContDiffAt ℝ k (ax b) x ∧ ContDiffAt ℝ k (ay b) x ∧ ContDiffAt ℝ k (az b m) x :=
  ⟨ofRealCLM.contDiff.contDiffAt.comp x ((X_regular b _ k).comp x angles.contDiff.contDiffAt),
   ofRealCLM.contDiff.contDiffAt.comp x ((Y_regular b _ k).comp x angles.contDiff.contDiffAt),
   contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp x
     ((phase_regular b _ k).comp x angles.contDiff.contDiffAt))⟩

theorem turn_regular (b : Direction) (m : ℝ) (h : ContDiffAt ℝ (↑(n+1:ℕ)) f x) :
    ContDiffAt ℝ n (turn b m f) x := by
  obtain ⟨ha,hb,hc⟩ := turn_coeff b m x n
  exact ((ha.mul (du_reg h 2)).add (hb.mul (du_reg h 3))).add
    (hc.mul (h.of_le (Nat.cast_le.mpr (Nat.le_succ _))))

theorem turns_regular (J : List Direction) (m : ℝ) (h : ContDiffAt ℝ k f x)
    (hj : n + J.length ≤ k) : ContDiffAt ℝ n (turns J m f) x := by
  induction J generalizing n with
  | nil => exact h.of_le (Nat.cast_le.mpr hj)
  | cons b J ih =>
    simp only [List.length_cons] at hj
    exact turn_regular b m (ih (by omega))

theorem turn_cut (b : Direction) (m : ℝ) (h : DifferentiableAt ℝ f (place u v z)) :
    turn b m f (place u v z) = lie b m (f ∘ place u v) z := by
  simp [turn,ax,ay,az,angle_place,lie,(d_angled h).1,(d_angled h).2,du,conormal]

theorem turns_cut (J : List Direction) (m : ℝ)
    (h : ∀ z, ContDiffAt ℝ k f (place u v z)) (hj : J.length ≤ k) :
    turns J m f ∘ place u v = lift J m (f ∘ place u v) := by
  induction J with
  | nil => rfl
  | cons b J ih =>
    simp only [List.length_cons] at hj
    rw [lift,turns,← ih (by omega)]
    exact funext fun z => turn_cut b m
      ((turns_regular J m (n:=1) (h z) (by omega)).differentiableAt (by simp))

theorem du_turn (b : Direction) (m : ℝ) (hi : Normal i) (h : ContDiffAt ℝ 2 f x) :
    du i (turn b m f) x = turn b m (du i f) x := by
  have ht : temporal [i] := by simpa [temporal] using hi
  obtain ⟨ha,hb,hc⟩ := turn_coeff b m x ([i] : List Slot).length
  obtain ⟨hu,hv,hw⟩ := turn_frozen b m
  have he : ContDiffAt ℝ (↑([i].length+1:ℕ)) f x := by simpa using h
  have hf := he.of_le (Nat.cast_le.mpr (Nat.le_succ [i].length))
  have h₂ := du_reg he 2
  have h₃ := du_reg he 3
  change iter [i] (turn b m f) x = _
  unfold turn
  rw [iter_add ((ha.mul h₂).add (hb.mul h₃)) (hc.mul hf) le_rfl,
    iter_add (ha.mul h₂) (hb.mul h₃) le_rfl,hu.iter ht h₂,hv.iter ht h₃,hw.iter ht hf,
    ← iter_du _ _ he,← iter_du _ _ he]
  rfl

theorem du_turns (J : List Direction) (m : ℝ) (hi : Normal i)
    (h : ContDiffAt ℝ k f x) (hj : J.length < k) :
    du i (turns J m f) x = turns J m (du i f) x := by
  induction J generalizing x with
  | nil => rfl
  | cons b J ih =>
    simp only [List.length_cons] at hj
    have hh := turns_regular J m (n:=2) h (by omega)
    rw [Nat.cast_ofNat] at hh
    rw [turns,du_turn _ _ hi hh,turns]
    have he : du i (turns J m f) =ᶠ[𝓝 x] turns J m (du i f) := by
      filter_upwards [h.eventually (Inputs.finite _)] with y hy
      exact ih hy (by omega)
    rw [turn,turn,he.self_of_nhds,du,du,D_congr he,D_congr he]
    rfl

theorem turn_horizontal (m : ℝ) (f : Scalar) (x : Vec) :
    du 2 f x = scale (angles x) *
        (-turn (basis 1) m f x + ↑(angles x 1)*turn (basis 2) m f x) ∧
    du 3 f x = scale (angles x) *
        (turn (basis 0) m f x - ↑(angles x 0)*turn (basis 2) m f x) := by
  have he : (weight (angles x):ℂ) * scale (angles x) = 1 := by
    exact_mod_cast weight_scale (angles x)
  simp [turn,basis,ax,ay,az,X,Y,phase]
  constructor
  · linear_combination -du 2 f x * he
  · linear_combination -du 3 f x * he

end Vacuum.Geometry.Spin.Spherical.Round
