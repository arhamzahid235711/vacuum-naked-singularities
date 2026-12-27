module

public import Vacuum.Fixed.JointSeries
import Mathlib.Tactic.Linarith

/-!
# Evaluation of angular jets at a moving height

Assume continuity of the metric logarithm at the lower scalar
order. The evaluated first and second height derivatives inherit
continuity, as do the first three derivatives of the azimuthal
coefficient synthesized at the lower vector order.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal

theorem derivative_eqOn {f g u v : ℝ → ℝ} (he : EqOn f g heights)
    (hu : ContinuousOn u heights) (hv : ContinuousOn v heights)
    (df : ∀ t ∈ strip, HasDerivAt f (u t) t) (dg : ∀ t ∈ strip, HasDerivAt g (v t) t) :
    EqOn u v heights := by
  apply strip_dense hu hv
  intro t ht
  exact (df t ht).unique ((dg t ht).congr_of_eventuallyEq
    (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hx => he hx))

theorem Profile.Regular.recovery {m : ℕ} {g : Profile} {c : Coeff}
    (h : g.Regular) (hi : g.Even) (hc : Represents m c g.φ) (hm : 7 ≤ m) :
    EqOn g.φ (series m 0 c) heights ∧
    EqOn g.φ₁ (series m 1 c) heights ∧
    EqOn g.φ₂ (series m 2 c) heights := by
  have h₀ := hc.recover (by omega) h.val hi
  have h₁ := derivative_eqOn h₀ h.one (series_cont (j := 1) (by omega) c)
    h.d₀ (series_deriv (by omega) c)
  exact ⟨h₀,h₁,derivative_eqOn h₁ h.two (series_cont (by omega) c)
    h.d₁ (series_deriv (by omega) c)⟩

theorem Twist.Regular.jets {z u : Twist} (h : z.Regular) (k : u.Regular)
    (he : EqOn z.b u.b heights) :
    EqOn z.b₁ u.b₁ heights ∧ EqOn z.b₂ u.b₂ heights ∧ EqOn z.b₃ u.b₃ heights := by
  have h₁ := derivative_eqOn he h.one k.one h.d₀ k.d₀
  have h₂ := derivative_eqOn h₁ h.two k.two h.d₁ k.d₁
  exact ⟨h₁,h₂,derivative_eqOn h₂ h.three k.three h.d₂ k.d₂⟩

theorem Target.conformal_curls {k : ℕ} {z u : Twist} {c : Coeff}
    (h : Target k c z) (k' : Target k c u) (g : Profile) :
    EqOn (g.A z) (g.A u) heights ∧ EqOn (g.B z) (g.B u) heights := by
  have he := twist_unique h.regular k'.regular h.odd k'.odd h.curl k'.curl
  obtain ⟨h₁,h₂,h₃⟩ := h.regular.jets k'.regular he
  constructor
  · intro t ht
    unfold Profile.A Twist.A
    rw [he ht,h₁ ht]
  intro t ht
  unfold Profile.B Twist.B Twist.D
  rw [h₁ ht,h₂ ht,h₃ ht]

variable {X : Type*} [TopologicalSpace X] {S : Set X} {w : X → ℝ}
    {c : X → Coeff} {g : X → Profile} {z : X → Twist}

structure JointProfile (S : Set X) (w : X → ℝ) (g : X → Profile) : Prop where
  value : ContinuousOn (fun x => (g x).φ (w x)) S
  first : ContinuousOn (fun x => (g x).φ₁ (w x)) S
  second : ContinuousOn (fun x => (g x).φ₂ (w x)) S

structure JointTwist (S : Set X) (w : X → ℝ) (z : X → Twist) : Prop where
  value : ContinuousOn (fun x => (z x).b (w x)) S
  first : ContinuousOn (fun x => (z x).b₁ (w x)) S
  second : ContinuousOn (fun x => (z x).b₂ (w x)) S
  third : ContinuousOn (fun x => (z x).b₃ (w x)) S

theorem joint_profile {m : ℕ} (hm : 7 ≤ m)
    (hc : ContinuousOn c S) (hw : ContinuousOn w S) (hi : MapsTo w S heights)
    (hg : ∀ x ∈ S, (g x).Regular ∧ (g x).Even ∧ Represents m (c x) (g x).φ) :
    JointProfile S w g := by
  have he (x) (hx : x ∈ S) :=
    (hg x hx).1.recovery (hg x hx).2.1 (hg x hx).2.2 hm
  exact ⟨(series_joint (j := 0) (m := m) (by omega) hc hw hi).congr
      (fun x hx => (he x hx).1 (hi hx)),
    (series_joint (j := 1) (m := m) (by omega) hc hw hi).congr
      (fun x hx => (he x hx).2.1 (hi hx)),
    (series_joint (j := 2) (m := m) (by omega) hc hw hi).congr
      (fun x hx => (he x hx).2.2 (hi hx))⟩

theorem joint_twist {k : ℕ} (hk : 7 ≤ k)
    (hc : ContinuousOn c S) (hw : ContinuousOn w S) (hi : MapsTo w S heights) :
    JointTwist S w (fun x => synthTwist k (c x)) := by
  have hv := potential_cont.comp_continuousOn hc
  unfold synthTwist
  exact ⟨series_joint (by omega) hv hw hi,series_joint (by omega) hv hw hi,
    series_joint (by omega) hv hw hi,series_joint (by omega) hv hw hi⟩

theorem joint_curls (hg : JointProfile S w g) (hz : JointTwist S w z)
    (hw : ContinuousOn w S) :
    ContinuousOn (fun x => (g x).A (z x) (w x)) S ∧
    ContinuousOn (fun x => (g x).B (z x) (w x)) S := by
  obtain ⟨g₀,g₁,g₂⟩ := hg
  obtain ⟨z₀,z₁,z₂,z₃⟩ := hz
  unfold Profile.A Profile.B Twist.A Twist.B Twist.D Meridian.R
  constructor <;> fun_prop

end Vacuum.Fixed.Zonal
