module

public import Vacuum.Geometry.FrontEnlargement
public import Vacuum.Geometry.RoundModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer of a genuine front differentiated flux across the pole
transition. Only the upper production of the norm, never the phase
or an angular derivative of it, needs to cross charts. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Filter Set MeasureTheory Complex
open scoped Topology

def WordBand (n : ℕ) (F : Scalar) :=
  ∀ v ∈ doubled, ∀ z, ContDiffAt ℝ n F (place 0 v z)

def Shared (m : ℕ) (F G : Scalar) :=
  ∀ v ∈ doubled, overlap m (F ∘ place 0 v) (G ∘ place 0 v)

def Crosses (E L : Tetrad) :=
  ∀ v ∈ doubled, ∀ z ∈ punctured, L 1 (changeChart (place 0 v z)) =
    D (E 1 (place 0 v z)) changeChart (place 0 v z)

structure FrameBand (E : Tetrad) (β : ℝ) : Prop where
  regular : ∀ v ∈ doubled, ∀ z ∈ square 2, ContDiffAt ℝ 1 (E 1) (place 0 v z)
  tangent : ∀ v ∈ doubled, ∀ z ∈ square 2, E 1 (place 0 v z) 0 = 0
  clock : ∀ v ∈ doubled, ∀ z ∈ square 2, E 1 (place 0 v z) 1 = 1
  cost : ∀ v ∈ doubled, ∀ z ∈ square 2, div (drift E v) z ≤ β

def bill (p : ℕ) (β : ℝ) (E : Tetrad) (F : Scalar) (x : Vec) :=
  16 * 2 ^ (2*p+2) * normSq (damped p E F x) +
    β * 2 ^ (2*p+1) * normSq (F x)

variable {m n : ℕ} {β v : ℝ} {E L : Tetrad} {F G : Scalar} {z : Point}

theorem Shared.words (h : Shared m F G) (hf : WordBand n F) (hg : WordBand n G)
    {J : List Direction} (hj : J.length ≤ n) :
    Shared m (turns J m F) (turns (J.map opposite) m G) := by
  intro t ht
  rw [turns_cut _ _ (hf _ ht) hj,turns_cut _ _ (hg _ ht) (by simpa)]
  exact (h _ ht).words (n:=n)
    (fun y => (hf _ ht y).comp y (place_regular _ _ y _))
    (fun y => (hg _ ht y).comp y (place_regular _ _ y _)) hj

theorem WordBand.turn (hf : WordBand n F) (m : ℕ)
    {J : List Direction} (hj : J.length < n) :
    WordBand 1 (turns J m F) := fun _ ht y => turns_regular J _ (n:=1) (hf _ ht y) (by omega)

theorem Shared.weight (h : Shared m F G) (p : ℕ) (hv : v ∈ doubled) (hz : z ∈ punctured) :
    weighted p G (place 0 v (invert z)) = weighted p F (place 0 v z) := by
  have he := h _ hv z hz
  simp only [Function.comp_apply] at he
  simp only [weighted,he,normSq_eq_norm_sq,norm_mul,norm_pow,norm_unit hz,one_pow,one_mul]
  rfl

theorem Shared.move (h : Shared m F G) (p : ℕ) (hf : WordBand 1 F) (hg : WordBand 1 G)
    (he : FrameBand E β) (hj : Crosses E L)
    (hv : v ∈ Ioo 1 2) (hz : z ∈ punctured) (hs : z ∈ square 2) :
    production p L G (place 0 v (invert z)) = production p E F (place 0 v z) := by
  have ht : v ∈ doubled := Ioo_subset_Icc_self hv
  let x := place 0 v z
  have hx : angles x ∈ punctured := by rw [show x = _ from rfl,angle_place]; exact hz
  have hh : x 1 ∈ Ioo 1 2 := hv
  have hc := (chart_smooth hx 1).differentiableAt one_ne_zero
  have hd : ContDiffAt ℝ 1 G (changeChart x) := by
    unfold x; rw [transition]; exact hg _ ht _
  have hu := (weighted_reg p hd).differentiableAt one_ne_zero
  have ha : ∀ᶠ y in 𝓝 x, y 0 = 0 → weighted p G (changeChart y) = weighted p F y := by
    filter_upwards [angles.continuous.continuousAt.eventually (punctured_open.eventually_mem hx),
        (coord 1).continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem hh)]
        with y hy hy' h0
    have ha := h.weight p (Ioo_subset_Icc_self (show y 1 ∈ Ioo 1 2 from hy')) hy
    rw [change_apply,h0,ha,← h0,place_angles]
  have hD := D_front_congr (x:=x) (f:=weighted p G ∘ changeChart) rfl
    (he.tangent _ ht _ hs) (hu.comp x hc)
    ((weighted_reg p (hf _ ht _)).differentiableAt one_ne_zero) ha
  rw [D_comp _ hu hc,← hj _ ht z hz] at hD
  rw [production,production,← transition,hD]

theorem bill_nonneg (p : ℕ) (hb : 0 ≤ β) (L : Tetrad) (G : Scalar) (x : Vec) :
    0 ≤ bill p β L G x := by
  have ht := normSq_nonneg (damped p L G x)
  have hf := normSq_nonneg (G x)
  unfold bill
  positivity

theorem bill_cont (p : ℕ) (he : FrameBand E β) (hf : WordBand 1 F) :
    FrontContinuous (bill p β E F) := by
  intro t ht y hy
  have hd := hf _ ht y
  have hL := (hd.continuousAt_fderiv (by simp)).clm_apply (he.regular _ ht _ (inner hy)).continuousAt
  have hn : (coord 1) (place 0 t y) ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
  have hc := (continuousAt_const (y:=((p:ℝ)+1))).div (coord 1).continuous.continuousAt hn
  have hr : ContinuousAt (damped p E F) (place 0 t y) :=
    hL.add ((ofRealCLM.continuous.continuousAt.comp hc).mul hd.continuousAt)
  exact (continuousAt_const.mul (continuous_normSq.continuousAt.comp hr)).add
    (continuousAt_const.mul (continuous_normSq.continuousAt.comp hd.continuousAt))

end Vacuum.Geometry.Spin.Spherical.Round.Front
