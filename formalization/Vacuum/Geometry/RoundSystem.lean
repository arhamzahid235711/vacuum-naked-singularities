module

public import Vacuum.Geometry.RoundInverseBound
import Mathlib.Tactic.Ring

/-!
A version allowing subtraction of a comparison cut before
estimating. It assumes the uncommuted geometric identity in a
germ and the ordinary chart transition in a germ. The physical
instance below obtains both from the actual vacuum and frame
equations in the two charts.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Filter
open scoped Topology

structure System where
  shear : Scalar
  scalar : Scalar
  rhs : Scalar

structure System.Valid (A : System) (n : ℕ) (u v : ℝ) : Prop where
  shape : sliceReg (n+2) A.shear u v
  trace : sliceReg (n+2) A.scalar u v
  relation : ∀ z, A.rhs =ᶠ[𝓝 (place u v z)] fun x =>
    raw (-1) 2 A.shear x - raw 1 0 A.scalar x

structure Pair (A B : System) (n : ℕ) (u v : ℝ) : Prop where
  first : A.Valid n u v
  second : B.Valid n u v
  shear : ∀ z ∈ punctured, ∀ᶠ x in 𝓝 (place u v z),
    B.shear (changeChart x) = changePhase x ^ 2 * A.shear x
  scalar : ∀ z ∈ punctured, ∀ᶠ x in 𝓝 (place u v z),
    B.scalar (changeChart x) = A.scalar x

variable {A B C H : System} {n : ℕ} {u v : ℝ} {J : List Slot}
    {M N : Lorentz} {E F : Tetrad} {a : Slot}

def physical (M : Lorentz) (E : Tetrad) (a : Slot) : System :=
  ⟨shapeShear M E a,shapeScalar M E a,rawSource M E a⟩

theorem physical_valid (ho : ∀ z, OpticalAt M E (place u v z)) (hv : M.IsVacuum)
    (hr : ∀ z, Reserve M E (n+1) (place u v z)) (ha : Normal a) :
    (physical M E a).Valid n u v := by
  refine ⟨fun z => (shape_regular (hr z) a).1,fun z => (shape_regular (hr z) a).2,?_⟩
  intro z
  filter_upwards [(ho z).optical_near,region_open.eventually_mem (hr z).patch_mem.1] with x hx hu
  simp only [physical,raw_identity hx hv ha hu,add_sub_cancel_left]

theorem Atlas.pair (h : Atlas M N E F n u v) (ha : Normal a) :
    Pair (physical M E a) (physical N F a) n u v := by
  have he (z : Point) (hz : z ∈ punctured) :
      ∀ᶠ x in 𝓝 (place u v z), TransitionAt M N E F changeChart changePhase x := by
    apply transition_near (h.transition z hz) (h.regular₁ z).toFrameTwo
    rw [Round.transition]
    exact (h.regular₂ _).toFrameTwo
  exact ⟨physical_valid h.optical₁ h.vacuum₁ h.regular₁ ha,
    physical_valid h.optical₂ h.vacuum₂ h.regular₂ ha,
    fun z hz => (he z hz).mono fun _ hx => hx.shear ha,
    fun z hz => (he z hz).mono fun _ hx => hx.scalar ha⟩

theorem System.Valid.regular (h : A.Valid n u v) : sliceReg (n+1) A.rhs u v := by
  intro z
  exact ((raw_regular (-1) 2 (h.shape z)).sub
    (raw_regular 1 0 (h.trace z))).congr_of_eventuallyEq (h.relation z)

theorem System.Valid.commutes (h : A.Valid n u v) (ht : temporal J) (hj : J.length ≤ n) :
    lower 2 (cut J A.shear u v) =
      raiseScalar (cut J A.scalar u v) + cut J A.rhs u v := by
  funext z
  have hh := h.shape.weaken (k:=J.length+1) (by omega) z
  have hk := h.trace.weaken (k:=J.length+1) (by omega) z
  have hs := raw_regular (-1) 2 hh
  have ht' := raw_regular 1 0 hk
  have hm : iter J (fun y => -(raw 1 0 A.scalar y)) (place u v z) =
      -iter J (raw 1 0 A.scalar) (place u v z) :=
    iter_linear (-(ContinuousLinearMap.id ℝ ℂ)) ht' le_rfl
  simp only [cut,Pi.add_apply,Function.comp_apply,iter_congr (h.relation z),sub_eq_add_neg]
  rw [iter_add hs ht'.neg le_rfl,hm,raw_commutes _ _ ht hh,raw_commutes _ _ ht hk,
    raw_cut _ _ (iter_diff J hh (by omega)),raw_cut _ _ (iter_diff J hk (by omega)),
    edth_lower,edth_raise]
  ring

theorem Pair.overlaps (h : Pair A B n u v) (ht : temporal J) (hj : J.length ≤ n) :
    overlap 2 (cut J A.shear u v) (cut J B.shear u v) ∧
    overlap 0 (cut J A.scalar u v) (cut J B.scalar u v) := by
  have he {f g : Scalar} {k : ℕ} (hf : sliceReg (n+2) f u v) (hg : sliceReg (n+2) g u v)
      (hh : ∀ z ∈ punctured, ∀ᶠ x in 𝓝 (place u v z),
        g (changeChart x) = changePhase x ^ k * f x) :
      overlap k (cut J f u v) (cut J g u v) := by
    intro z hz
    have hp : angles (place u v z) ∈ punctured := by rwa [angle_place]
    have hr : ContDiffAt ℝ J.length g (changeChart (place u v z)) := by
      rw [transition]
      exact hg.weaken (by omega) _
    have hw := temporal_transition hp (hh z hz) ht (hf.weaken (by omega) z) hr
    rw [transition,changePhase,angle_place] at hw
    exact hw
  refine ⟨he h.first.shape h.second.shape h.shear,he h.first.trace h.second.trace ?_⟩
  exact fun z hz => (h.scalar z hz).mono fun _ hx => by rw [hx,pow_zero,one_mul]

def System.difference (A B : System) : System :=
  ⟨A.shear - B.shear,A.scalar - B.scalar,A.rhs - B.rhs⟩

theorem raw_difference {x : Vec} {f g : Scalar} (δ m : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    raw δ m (f-g) x = raw δ m f x - raw δ m g x := by
  change raw δ m (fun y => f y - g y) x = _
  simp only [raw,du,D_sub _ hf hg]
  ring

theorem System.Valid.difference (h : A.Valid n u v) (g : C.Valid n u v) :
    (A.difference C).Valid n u v := by
  refine ⟨fun z => (h.shape z).sub (g.shape z),fun z => (h.trace z).sub (g.trace z),?_⟩
  intro z
  filter_upwards [h.relation z,g.relation z,
    (h.shape z).eventually (Inputs.finite _),(h.trace z).eventually (Inputs.finite _),
    (g.shape z).eventually (Inputs.finite _),(g.trace z).eventually (Inputs.finite _)]
    with x hx hy ha hb hc hd
  simp only [System.difference,Pi.sub_apply,hx,hy,
    raw_difference _ _ (ha.differentiableAt (by simp)) (hc.differentiableAt (by simp)),
    raw_difference _ _ (hb.differentiableAt (by simp)) (hd.differentiableAt (by simp))]
  ring

theorem Pair.difference (h : Pair A B n u v) (g : Pair C H n u v) :
    Pair (A.difference C) (B.difference H) n u v := by
  refine ⟨h.first.difference g.first,h.second.difference g.second,?_,?_⟩
  · intro z hz
    filter_upwards [h.shear z hz,g.shear z hz] with x hx hy
    simp only [System.difference,Pi.sub_apply,hx,hy,mul_sub]
  · intro z hz
    filter_upwards [h.scalar z hz,g.scalar z hz] with x hx hy
    simp only [System.difference,Pi.sub_apply,hx,hy]

end Vacuum.Geometry.Spin.Spherical.Round
