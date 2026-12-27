module

public import Vacuum.Geometry.JetConormal
public import Vacuum.Geometry.SlopeWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full conormal jet of a field vanishing on u=0 is bounded by
O(e |u|), uniformly in the smooth launch data. Only one ordinary
derivative beyond the measured order is used. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round
open scoped Topology ContDiff

structure OffFront (n : ℕ) where
  M : Lorentz
  E : Tetrad
  x : Vec
  S : Set Vec
  e : ℝ
  small : e ≤ 1
  here : x ∈ S
  ne : x 0 ≠ 0
  full : S ⊆ RatioBand.full
  reach : Reached S (1/5)
  near : Near n M E S e
  adapted : ∀ x ∈ S, x 0 = 0 → FrontAt M E x

namespace OffFront

def base (n : ℕ) : Table (OffFront n) :=
  ⟨OffFront.x,OffFront.e,fun p => p.near.nonneg,OffFront.small⟩

variable {n m : ℕ} {F : Lorentz → Tetrad → Scalar}

def trial (p : OffFront n) {x : Vec} (hx : x ∈ p.S) : Trial n :=
  ⟨p.M,p.E,x,p.S,p.e,p.small,hx,strip_broad (by norm_num) le_rfl (p.full hx),p.near⟩

theorem transfer {G : Lorentz → Tetrad → Vec → ℝ}
    (h : Priced (Trial.base n) (fun p => G p.M p.E p.x)) :
    Priced (base n) (fun p => G p.M p.E p.x) := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA,fun p => ha (p.trial p.here)⟩

theorem annular (p : OffFront n) : Annular p.x := RatioBand.annulus (p.full p.here) p.ne

def Vanishing (F : Lorentz → Tetrad → Scalar) :=
  ∀ {M E x}, FrontAt M E x → F M E x = 0

theorem jump_word (h : Close (Trial.base n) (m+1) (fun p => F p.M p.E) (fun _ _ => 0))
    (hv : Vanishing F) (w : List Slot) (hw : w.length ≤ m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : OffFront n,
      normSq (iter w (F p.M p.E) p.x) ≤ A*(p.e)^2 * |p.x 0|^2 := by
  have he := h.small_word Trial.compact_mem w (m:=1) (by omega)
  obtain ⟨C,hC,hc⟩ := (he.der 0).here
  refine ⟨C^2,by positivity,?_⟩
  intro p
  obtain ⟨r,R,_,t,ht,hx,hr⟩ := p.reach p.x p.here p.ne
  let f := F p.M p.E
  have hd (s : ℝ) (hs : s ∈ Icc 0 R) :
      DifferentiableAt ℝ (iter w f) (r.point s) :=
    (he.first (p.trial (hr hs))).differentiableAt (by simp)
  have hb (s : ℝ) (hs : s ∈ Icc 0 R) :
      ‖r.source (iter w f) s‖ ≤ C*p.e := by
    rw [SignedRay.source,norm_smul,Real.norm_eq_abs,r.unit,one_mul]
    have hh := (hc (p.trial (hr hs))).2.2
    simp only [D_const,sub_zero] at hh
    exact hh
  have h₀ : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,ht.1.le.trans ht.2⟩
  have hz : iter w f (r.point 0) = 0 :=
    iter_zero_trace r.point_zero (h.first (p.trial (hr h₀))) (hw.trans (Nat.le_succ _))
      ((p.adapted _ (hr h₀) r.point_zero).front_near.mono fun _ ha hu => hv (ha hu))
  have hh := (convex_Icc (0:ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (r.derive (hd s hs)).hasDerivWithinAt) hb h₀ (Ioc_subset_Icc_self ht)
  simp only [Function.comp_apply,hz,sub_zero,Real.norm_eq_abs] at hh
  rw [← hx,r.point_size ht.1.le,normSq_eq_norm_sq,← mul_pow,← mul_pow]
  rw [abs_of_pos ht.1] at hh
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

theorem jump (h : Close (Trial.base n) (m+1) (fun p => F p.M p.E) (fun _ _ => 0))
    (hv : Vanishing F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : OffFront n,
      sumSq m (F p.M p.E) p.x ≤ A*p.e^2 * |p.x 0|^2 := by
  let J := bundle m
  have hh : ∀ w : {w // w ∈ J}, ∃ A : ℝ, 0 ≤ A ∧ ∀ p : OffFront n,
      normSq (iter w.val (F p.M p.E) p.x) ≤ A*p.e^2 * |p.x 0|^2 :=
    fun w => jump_word h hv w.val ((mem_bundle _ _).mp w.property)
  choose a hA ha using hh
  refine ⟨∑ w, a w,Finset.sum_nonneg (fun w _ => hA w),?_⟩
  intro p
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => ha w p)
  rw [← Finset.sum_mul,← Finset.sum_mul] at ht
  rw [sumSq,← Finset.sum_attach]
  exact ht

end OffFront
end Vacuum.Geometry.Spin.Spherical.Launch
