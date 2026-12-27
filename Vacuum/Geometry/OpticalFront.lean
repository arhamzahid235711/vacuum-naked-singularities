module

public import Vacuum.Geometry.SpinCodazzi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A null front u=0 in a signed chart. The fields L, e₁ and e₂ are
tangent there, and N(u)=1 there. These are restrictions on the
values of the frame on the front only. We prove that ∇ₗL is a
multiple of L on this front and recover the symmetry of l.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

open Filter
open scoped Topology

/-- The signed optical chart uses coordinate 0 for u. -/
structure FrontAt (M : Lorentz) (E : Tetrad) (x : Vec) : Prop extends OpticalAt M E x where
  front : x 0 = 0
  adapted : ∀ᶠ y in 𝓝 x, y 0 = 0 → ∀ i, E i y 0 = if i = 0 then 1 else 0

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem OpticalAt.optical_near (h : OpticalAt M E x) : ∀ᶠ y in 𝓝 x, OpticalAt M E y := by
  obtain ⟨v,hv,he⟩ := h.gradient
  have hd (i : Slot) := (h.regular i).eventually (by simp)
  filter_upwards [h.frame_near,eventually_all.mpr hd,eventually_eventually_nhds.mpr h.parallel,
    hv.eventually (by simp),eventually_eventually_nhds.mpr he] with y hy hy' hp hv' he'
  exact ⟨⟨hy,hy'⟩,hp,⟨v,hv',he'⟩⟩

theorem FrontAt.front_near (h : FrontAt M E x) :
    ∀ᶠ y in 𝓝 x, y 0 = 0 → FrontAt M E y := by
  filter_upwards [h.optical_near,eventually_eventually_nhds.mpr h.adapted] with y hy ha
  exact fun he => ⟨hy,he,ha⟩

/-- Two differentiable functions agreeing on the front have the same
tangential derivatives, without any normal derivative compatibility. -/
theorem D_front_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : Vec → V} {a : Vec} (hx : x 0 = 0) (ha : a 0 = 0)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : ∀ᶠ y in 𝓝 x, y 0 = 0 → f y = g y) : D a f x = D a g x := by
  let r : ℝ → Vec := fun t => x + t • a
  have hr : HasDerivAt r a 0 := by
    simpa [r] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  have h0 : r 0 = x := by simp [r]
  have eq : (f ∘ r) =ᶠ[𝓝 0] (g ∘ r) := by
    have ht : Tendsto r (𝓝 0) (𝓝 x) := h0 ▸ hr.continuousAt
    filter_upwards [ht.eventually he] with t ht'
    exact ht' (by simp [r,hx,ha])
  have hd (l : Vec → V) (hl : DifferentiableAt ℝ l x) :
      HasDerivAt (l ∘ r) (D a l x) 0 := by
    rw [← h0] at hl
    simpa only [h0,D] using hl.hasFDerivAt.comp_hasDerivAt 0 hr
  exact (hd f hf).unique ((hd g hg).congr_of_eventuallyEq eq)

theorem FrontAt.adapted_here (h : FrontAt M E x) (i : Slot) :
    E i x 0 = if i = 0 then 1 else 0 := h.adapted.self_of_nhds h.front i

theorem FrontAt.tangent (h : FrontAt M E x) {i : Slot} (hi : i ≠ 0) :
    E i x 0 = 0 := by simp [h.adapted_here,hi]

theorem FrontAt.D_field (h : FrontAt M E x) {i : Slot} (hi : i ≠ 0) (j : Slot) :
    D (E i x) (E j) x 0 = 0 := by
  have hd := (coord 0).differentiableAt.comp x (h.diff j)
  have he := D_front_congr h.front (h.tangent hi) hd
    (differentiableAt_const (if j = 0 then 1 else 0 : ℝ))
    (h.adapted.mono fun _ h' h0 => h' h0 j)
  rw [D_const,D_comp _ (coord 0).differentiableAt (h.diff j)] at he
  simpa [D] using he

/-- Tangency of the bracket forces the transverse component to vanish. -/
theorem FrontAt.no_N (h : FrontAt M E x) {i j : Slot} (hi : i ≠ 0) (hj : j ≠ 0) :
    raised M E x i j 0 = raised M E x j i 0 := by
  have he : br (E i) (E j) x 0 = 0 := by
    simp [br,h.D_field hi,h.D_field hj]
  rw [h.bracket] at he
  simpa [Fin.sum_univ_four,h.adapted_here,sub_eq_zero] using he

theorem FrontAt.l_symmetric (h : FrontAt M E x) {i j : Slot} (hi : i ≠ 0) (hj : j ≠ 0) :
    rot M E i 1 j x = rot M E j 1 i x := by
  have he := h.no_N hi hj
  rw [h.raised_N,h.raised_N,h.skew i j 1,h.skew j i 1] at he
  linear_combination 2 * he

theorem FrontAt.pregeodesic (h : FrontAt M E x) {i : Slot} (hi : i ≠ 0) :
    rot M E 1 1 i x = 0 := by rw [h.l_symmetric (by decide) hi,h.diag]

theorem FrontAt.generator (h : FrontAt M E x) :
    M.along (E 1) (E 1) x = -boost M E 1 x • E 1 x := by
  rw [h.expand_along]
  have he := h.pregeodesic (show (2:Slot) ≠ 0 by decide)
  have hf := h.pregeodesic (show (3:Slot) ≠ 0 by decide)
  unfold rot at he hf
  simp [Fin.sum_univ_four,raised,Coefficients.matrix,coeff,he,hf,boost,rot]

theorem FrontAt.C_zero (h : FrontAt M E x) : (coeff M E x (E 1 x)).C = 0 := by
  apply Complex.ext
  · change rot M E 1 1 2 x / 2 = 0
    rw [h.pregeodesic (by decide),zero_div]
  · change -rot M E 1 1 3 x / 2 = 0
    rw [h.pregeodesic (by decide),neg_zero,zero_div]

theorem FrontAt.D_acceleration (h : FrontAt M E x) {i j : Slot} (hi : i ≠ 0) (hj : j ≠ 0) :
    D (E i x) (rot M E 1 1 j) x = 0 := by
  have he := D_front_congr h.front (h.tangent hi) (h.rot_diff 1 1 j)
    (differentiableAt_const 0)
    (h.front_near.mono fun _ hf h0 => (hf h0).pregeodesic hj)
  rwa [D_const] at he

end Vacuum.Geometry.Spin
