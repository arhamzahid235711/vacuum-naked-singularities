module

public import Vacuum.Fixed.Twist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity and uniqueness of the axial curl

Invariance under the proper half-turn sends an azimuthal coefficient
to an odd function. Both curls are even. Equality of first curls
fixes the full azimuthal field by the flux at a pole.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal
open Meridian

def Reflects (s : ℝ) (f : ℝ → ℝ) : Prop := ∀ x, |x| ≤ 1 → f (-x) = s*f x

def Invariant (f : ℝ → ℝ) := ∀ x, |x| ≤ 1 → f (-x) = f x

theorem strip_dense {f g : ℝ → ℝ} (hf : ContinuousOn f heights) (hg : ContinuousOn g heights)
    (hi : EqOn f g strip) : EqOn f g heights := by
  have h : strip ⊆ {x ∈ heights | f x = g x} := fun _ hx => ⟨Ioo_subset_Icc_self hx,hi hx⟩
  have hc := closure_minimal h (isClosed_Icc.isClosed_eq hf hg)
  unfold strip at hc
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at hc
  exact fun _ hx => (hc hx).2

theorem radius_pos {t : ℝ} (ht : t ∈ strip) : 0 < R t := by
  unfold R
  nlinarith [ht.1,ht.2]

theorem Reflects.derivative {f g : ℝ → ℝ} {s : ℝ} (h : Reflects s f)
    (hc : ContinuousOn g heights) (hd : ∀ x ∈ strip, HasDerivAt f (g x) x) :
    Reflects (-s) g := by
  have hr : MapsTo (fun x : ℝ => -x) heights heights := by
    intro x hx
    exact abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hx)
  have he : EqOn (fun x => g (-x)) (fun x => -s*g x) heights := by
    refine strip_dense (hc.comp continuousOn_neg hr) (hc.const_mul _) ?_
    intro x hx
    have hn : -x ∈ strip := by constructor <;> linarith [hx.1,hx.2]
    have hl : HasDerivAt (fun t => f (-t)) (g (-x) * -1) x :=
      (hd (-x) hn).comp x (hasDerivAt_id' x).neg
    have ht : (fun t => f (-t)) =ᶠ[𝓝 x] (fun t => s*f t) :=
      eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun t ht => h t (abs_le.mpr ht)
    have hd' := hl.unique (((hd x hx).const_mul s).congr_of_eventuallyEq ht)
    dsimp only
    linarith
  exact fun x hx => he (abs_le.mp hx)

/-- The same lemma rules out a nonzero divergence-free meridional
flux. The pole condition and the open interval equation suffice. -/
theorem zero_flux {f : ℝ → ℝ} (hf : ContinuousOn f heights) (hp : f (-1) = 0)
    (hd : ∀ t ∈ strip, HasDerivAt f 0 t) : ∀ x ∈ heights, f x = 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with he | hlt
  · rwa [← he]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
    (hf.mono (Icc_subset_Icc_right hx.2)) (fun t ht => hd t ⟨ht.1,ht.2.trans_le hx.2⟩)
  rw [eq_div_iff (sub_ne_zero.mpr hlt.ne'),hp,sub_zero,zero_mul] at he
  exact he.symm

namespace Twist

def Odd (z : Twist) := Reflects (-1) z.b

variable {z u : Twist}

theorem Regular.even (h : z.Regular) (hi : z.Odd) : Invariant z.A ∧ Invariant z.B := by
  have h₀ : Reflects (-1) z.b := hi
  have h₁ := h₀.derivative h.one h.d₀
  have h₂ := h₁.derivative h.two h.d₁
  have h₃ := h₂.derivative h.three h.d₂
  constructor
  · intro x hx
    rw [A,A,h₀ x hx,h₁ x hx]
    unfold R
    ring
  intro x hx
  rw [B,B,h₁ x hx,h₂ x hx,h₃ x hx]
  unfold R
  ring

theorem Regular.unique (h : z.Regular) (k : u.Regular) (hh : EqOn z.A u.A heights) :
    EqOn z.b u.b heights := by
  have hf : ContinuousOn (fun t => R t*z.b t-R t*u.b t) heights :=
    (radius_cont.mul h.val).sub (radius_cont.mul k.val)
  have he := zero_flux hf (by norm_num [R]) (by
    intro t ht
    simpa only [hh (Ioo_subset_Icc_self ht),sub_self] using (h.curl t ht).fun_sub (k.curl t ht))
  apply strip_dense h.val k.val
  intro t ht
  exact mul_left_cancel₀ (radius_pos ht).ne' (sub_eq_zero.mp (he t (Ioo_subset_Icc_self ht)))

end Twist
end Vacuum.Fixed.Zonal
