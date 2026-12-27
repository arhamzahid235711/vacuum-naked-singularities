module

public import Vacuum.Cap.InverseChart
public import Vacuum.Cap.PullbackJets

/-!
# Ordinary metric and frame estimates across a spherical chart overlap

The source square and its inverse image are closed. The frame formulas
are applied on neighborhoods, not merely on a subset of each angular
cut. This matters when a chart edge meets a scale endpoint.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Spherical Round Calc Filter Set
open scoped Topology

structure Coordinates (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ) (K : Set Vec) : Prop where
  metric : ∀ i l, Ordinary k (fun j => entry (M j) i l) K
  frame : ∀ i l, Ordinary k (fun j x => E j i x l) K

namespace Coordinates

variable {M N : ℕ → Lorentz} {E F : ℕ → Tetrad} {K H : Set Vec} {k : ℕ}

theorem glue (h : Coordinates M E k K) (g : Coordinates M E k H) :
    Coordinates M E k (K ∪ H) :=
  ⟨fun i l => Estimate.glue (h.metric i l) (g.metric i l),
    fun i l => Estimate.glue (h.frame i l) (g.frame i l)⟩

theorem restrict (h : Coordinates M E k K) (ht : H ⊆ K) : Coordinates M E k H :=
  ⟨fun i l => (h.metric i l).restrict ht,fun i l => (h.frame i l).restrict ht⟩

theorem bilinear (G : Lorentz) (x a b : Vec) :
    G.g x a b = ∑ i, ∑ l, a i * (b l * entry G i l x) := by
  conv_lhs => rw [← vec_expand a,← vec_expand b]
  simp [map_sum,Finset.mul_sum,entry]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem vector (v : Vec) (g : Vec → Vec) (x : Vec) (l : Slot) :
    D v g x l = ∑ i, v i * D (axis i) g x l := by
  conv_lhs => rw [← vec_expand v]
  simp [D,map_sum,Finset.sum_apply]

variable (hc : IsCompact K) (hx : ∀ x ∈ K, angles x ∈ punctured)
    (h : Coordinates N F k (changeChart '' K))
    (hp : ∀ᶠ j in atTop, ∀ x ∈ K, TransitionAt (M j) (N j) (E j) (F j) changeChart changePhase x)

include hc hx

theorem forward (i l : Slot) : Ordinary k (fun _ x => D (axis i) changeChart x l) K := by
  apply Estimate.fixed hc
  intro x hx'
  exact contDiffAt_pi.mp (D_regular _ (chart_smooth (hx x hx') (k+1)) le_rfl) l

theorem back (i l : Slot) :
    Ordinary k (fun _ x => D (axis i) changeChart (changeChart x) l) K := by
  apply Estimate.fixed hc
  intro x hx'
  have ht := Switch.there (hx x hx')
  exact (contDiffAt_pi.mp (D_regular _ (chart_smooth ht (k+1)) le_rfl) l).comp x
    (chart_smooth (hx x hx') k)

include h

theorem switched (i l : Slot) : Ordinary k (fun j x => F j i (changeChart x) l) K := by
  exact Estimate.compose hc (h.frame i l) (fun _ hy => chart_smooth (hx _ hy) k) (mapsTo_image _ _)

theorem project (i l : Slot) :
    Ordinary k (fun j x => D (F j i (changeChart x)) changeChart (changeChart x) l) K := by
  apply (Estimate.sum fun a => (switched hc hx h i a).mul (back hc hx a l)).congr
  exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ => vector _ _ _ _

include hp

theorem angular_metric (i l : Slot) : Ordinary k (fun j => entry (M j) i l) K := by
  have ht (a b : Slot) := Estimate.compose hc (h.metric a b)
    (fun _ hy => chart_smooth (hx _ hy) k) (mapsTo_image _ _)
  refine (Estimate.sum fun a => Estimate.sum fun b => (forward hc hx i a).mul
    ((forward hc hx l b).mul (ht a b))).congr ?_
  filter_upwards [hp] with j hj x hh
  filter_upwards [(hj x hh).isometry.metric] with y hy
  exact (hy (axis i) (axis l)).symm.trans (bilinear _ _ _ _)

theorem angular_normal (i l : Slot) (hi : Spin.Normal i) : Ordinary k (fun j x => E j i x l) K := by
  apply (project hc hx h i l).congr
  filter_upwards [hp] with j hj x hh
  filter_upwards [Switch.here (hx x hh),(hj x hh).normal] with y hy ht
  rw [ht i hi,Switch.inverse_D hy]

theorem angular_screen (l : Slot) :
    Ordinary k (fun j x => E j 2 x l) K ∧ Ordinary k (fun j x => E j 3 x l) K := by
  have re : Ordinary k (fun _ x => (changePhase (changeChart x)).re) K := by
    apply Estimate.fixed hc
    intro x hy
    exact Complex.reCLM.contDiff.contDiffAt.comp _
      ((Switch.smooth (Switch.there (hx x hy)) _).comp _ (chart_smooth (hx x hy) _))
  have im : Ordinary k (fun _ x => (changePhase (changeChart x)).im) K := by
    apply Estimate.fixed hc
    intro x hy
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      ((Switch.smooth (Switch.there (hx x hy)) _).comp _ (chart_smooth (hx x hy) _))
  have turn : ∀ᶠ j in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, E j 2 y =
      D (rotated₁ (F j) (changeChart y) (changePhase (changeChart y))) changeChart (changeChart y)
    ∧ E j 3 y =
      D (rotated₂ (F j) (changeChart y) (changePhase (changeChart y))) changeChart (changeChart y) := by
    filter_upwards [hp] with j hj x hh
    have hx' := hx _ hh
    have hu := Switch.backward (Switch.there hx') (by rw [Switch.twice hx']; exact hj _ hh :
      TransitionAt (M j) (N j) (E j) (F j) changeChart changePhase (changeChart (changeChart x)))
    filter_upwards [Switch.here hx',(chart_smooth hx' 0).continuousAt.eventually hu.turn]
      with y hy ht
    simpa only [Switch.twice hy] using ht.2
  have h₁ := project hc hx h 2 l
  have h₂ := project hc hx h 3 l
  constructor
  · apply ((re.mul h₁).sub (im.mul h₂)).congr
    filter_upwards [turn] with j hj x hh
    filter_upwards [hj x hh] with y hy
    simpa only [rotated₁,D,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      using! congrFun hy.1 l
  apply ((im.mul h₁).add (re.mul h₂)).congr
  filter_upwards [turn] with j hj x hh
  filter_upwards [hj x hh] with y hy
  simpa only [rotated₂,D,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    using! congrFun hy.2 l

theorem angular : Coordinates M E k K := by
  refine ⟨angular_metric hc hx h hp,?_⟩
  intro i l
  fin_cases i
  · exact angular_normal hc hx h hp _ _ (.inl rfl)
  · exact angular_normal hc hx h hp _ _ (.inr rfl)
  · exact (angular_screen hc hx h hp l).1
  exact (angular_screen hc hx h hp l).2

end Coordinates
