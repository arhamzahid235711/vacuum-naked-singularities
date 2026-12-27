module

public import Vacuum.Geometry.TiltNonlinear
import Mathlib.Tactic.FunProp

/-!
Pointwise tame estimate for the actual tilted incoming Codazzi
error. The threshold and constant are fixed before the metric,
data, front, regularization or point. There is no derivative of
the extreme curvature on the right and the only terms linear in
the undifferentiated connections are the boost and drift differences.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Set Filter
open scoped Topology

variable {K : Set Vec} {n : ℕ}

theorem radius_coeff : Calc.coeff (fun x => (radius x : ℂ)) := by
  apply Calc.coeff.real
  intro x _
  unfold radius
  fun_prop

namespace SourcePoint

theorem boost_regular (s : SourcePoint n K) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ContDiffAt ℝ n (deltaBoost s.M s.E s.f s.z) s.x := by
  have hh := TwoLevels.high (boost_control n)
  exact (hh.regular s.site).sub ((TiltSample.boost n hc hk).top.regular s.toTiltSample)

theorem drift_regular (s : SourcePoint n K) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ContDiffAt ℝ n (deltaCoord s.E s.f s.z 0) s.x := by
  have hh (i : Slot) := contDiffAt_pi.mp
    ((s.classical.tetrad i).of_le (Nat.cast_le.mpr (show n ≤ n+2 by omega))) 0
  exact (mk_regular (hh 2) (hh 3)).sub ((TiltSample.c_fit n hc hk).top.regular s.toTiltSample)

theorem linear_bound (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Rated loc n (fun s : SourcePoint n K => tiltLinear s.M s.E s.f s.z) linear := by
  have hb : Rated loc n (fun s : SourcePoint n K => deltaBoost s.M s.E s.f s.z) linear :=
    (Rated.self (fun s => s.boost_regular hc hk)).mono fun _ =>
      le_add_of_nonneg_right (sumSq_nonneg ..)
  have hd : Rated loc n (fun s : SourcePoint n K => deltaCoord s.E s.f s.z 0) linear :=
    (Rated.self (fun s => s.drift_regular hc hk)).mono fun _ =>
      le_add_of_nonneg_left (sumSq_nonneg ..)
  exact (hb.smooth rho_coeff hc hk (fun s => s.mem)).sub
    ((hd.smooth rho_coeff hc hk (fun s => s.mem)).smooth rho_coeff hc hk (fun s => s.mem))

theorem core_bound (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Rated loc n (fun s : SourcePoint n K => unshifted s.M s.E)
      (fun s => incomingCost n s.M s.E s.x) := by
  obtain ⟨C,hC,he⟩ := unshifted_estimate n hc hk
  exact ⟨fun s => Control.regular (unshifted_control n) s.site,core_nonneg,C,hC,
    fun s => he s.mem s.classical s.geometric⟩

theorem total (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    Rated loc n (fun s : SourcePoint n K => deltaSource s.M s.E s.f) price := by
  have h₁ := (core_bound n hc hk).mono (b:=price) fun s =>
    (le_add_of_nonneg_right s.linear_nonneg).trans (le_add_of_nonneg_right s.nonlinear_nonneg)
  have h₂ := (linear_bound n hc hk).mono (b:=price) fun s =>
    (le_add_of_nonneg_left s.core_nonneg).trans (le_add_of_nonneg_right s.nonlinear_nonneg)
  have h₃ := ((TiltSample.nonlinear n hc hk).pull toTiltSample).mono
    (b:=price) fun s => le_add_of_nonneg_left (add_nonneg s.core_nonneg s.linear_nonneg)
  apply (((h₁.add h₂).add h₃).smooth radius_coeff hc hk (fun s => s.mem)).congr
  exact fun s => (delta_source_germ s.classical s.steady).symm

end SourcePoint

theorem tilted_source_bound (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {M : Lorentz} {E : Tetrad} {x : Vec} {f : Vec → ℝ}
      {z : Slopes}, x ∈ K → ClassicalAt M E n x → geometrySum (low n) M E x ≤ 1 →
      ContDiffAt ℝ (↑(n+1:ℕ)) f x → ContDiffAt ℝ n (slope z) x →
      (∀ᶠ y in 𝓝 x, Steady f z y) → tiltSize (low n) f z x ≤ η →
      sumSq n (deltaSource M E f) x ≤ C * sourceSize n M E f z x := by
  obtain ⟨η,hη,h1,hs⟩ := tilt_threshold n hc hk
  obtain ⟨C,hC,he⟩ := (SourcePoint.total n hc hk).bound
  exact ⟨η,C,hη,hC,fun hx ho hg hf hz ht hl =>
    he ⟨⟨_,hx,_,_,hf,hz,ht.self_of_nhds.positive,hl.trans h1,hs hx hf hl⟩,_,_,ho,hg,ht⟩⟩

end Vacuum.Geometry.Spin.Spherical.Round
