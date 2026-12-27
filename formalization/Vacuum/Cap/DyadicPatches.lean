module

public import Vacuum.Cap.ScaleContact

/-!
# Gluing the estimates on overlapping normalized coordinate patches

The closed controlled pieces need not overlap on an open set. They
carry the transition of the actual fields on germs, which lets us glue
all their derivative estimates and recover open-set compactness.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Front Set Filter Topology

structure Controlled (M N : ℕ → Lorentz) (E F : ℕ → Tetrad) (k : ℕ)
    (U : Set Vec) : Prop where
  gauge : ∀ᶠ j in atTop, ∀ x ∈ U, PointGauge (M j) (E j) x ∧ FrameAt (M j) (E j) x
  transition : ∀ᶠ j in atTop, ∀ x ∈ U, angles x ∈ punctured →
    TransitionAt (M j) (N j) (E j) (F j) changeChart changePhase x
  coordinates : ∀ K ⊆ U, IsCompact K → (∀ x ∈ K, x 0 ≠ 0) → Coordinates M E (k+1) K

variable {M N L R : ℕ → Lorentz} {E F A B : ℕ → Tetrad}
    {a b d c : ℝ} {n k : ℕ} {K U V : Set Vec} {x : Vec}

theorem angular_band (hx : x ∈ band a b) : changeChart x ∈ band a b := by
  simpa only [band,mem_ofPred_eq,change_u,change_v] using hx

theorem Twin.control (h : Twin M N E F a b d n k) : Controlled M N E F k (band a b) := by
  refine ⟨?_,h.crossing,fun _ hs hc hz => h.full hc hs hz⟩
  filter_upwards [h.left.high,h.right.high,h.other.crossing] with j hl hr ht x hx
  rcases Round.cover (angles x) with hd|⟨hp,hi⟩
  · have hu := hl.1.chart x (band_disk hx hd)
    exact ⟨normalized_point hu,hu.toFrameAt⟩
  have hh := angular_band hx
  have hu := hr.1.chart (changeChart x) (band_disk hh (by rwa [change_angles]))
  have hv := ht _ hh (Switch.there hp)
  simpa only [Switch.twice hp] using
    (show PointGauge (M j) (E j) (changeChart (changeChart x)) ∧
      FrameAt (M j) (E j) (changeChart (changeChart x)) from
        ⟨Switch.gauge hv (normalized_point hu) (Switch.there hp),hv.right⟩)

theorem Controlled.glue (h : Controlled M N E F k U) (g : Controlled M N E F k V)
    (hu : IsClosed U) (hv : IsClosed V) : Controlled M N E F k (U ∪ V) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h.gauge,g.gauge] with j hj gj x hx
    exact hx.elim (hj x) (gj x)
  · filter_upwards [h.transition,g.transition] with j hj gj x hx
    exact hx.elim (hj x) (gj x)
  intro K hs hc hz
  have hl := h.coordinates _ inter_subset_right (hc.inter_right hu) (fun _ hy => hz _ hy.1)
  have hr := g.coordinates _ inter_subset_right (hc.inter_right hv) (fun _ hy => hz _ hy.1)
  exact (hl.glue hr).restrict fun _ hy =>
    (hs hy).imp (fun t => ⟨hy,t⟩) (fun t => ⟨hy,t⟩)

def ChangeUnits (M L : ℕ → Lorentz) (E A : ℕ → Tetrad) (c : ℝ) (U : Set Vec) :=
  ∀ᶠ j in atTop, ∀ x ∈ U, ScaleMatch c (M j) (L j) (E j) (A j) (dilate c) x

theorem Controlled.units (h : Controlled L R A B k V) (hc : 0 < c)
    (ht : MapsTo (dilate c) U V) (hu : MapsTo changeChart U U)
    (he : ChangeUnits M L E A c U) (hf : ChangeUnits N R F B c U) :
    Controlled M N E F k U := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h.gauge,he] with j hj hj' x hx
    obtain ⟨hn,hr⟩ := hj _ (ht hx)
    exact ⟨Units.gauge (hj' x hx) hn hr,Units.adapted (hj' x hx) hr⟩
  · filter_upwards [h.transition,he,hf] with j hj hj' gj x hx hp
    exact Units.transition (hj' x hx) (gj _ (hu hx)) hp (hj _ (ht hx) (by rwa [Units.angular]))
  intro K hs hK hz
  have hs' : dilate c '' K ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact ht (hs hx)
  have hz' : ∀ x ∈ dilate c '' K, x 0 ≠ 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact mul_ne_zero hc.ne' (hz _ hx)
  exact Units.recover hK (h.coordinates _ hs' (hK.image (dilate c).continuous) hz')
    (he.mono fun _ hj _ hx => hj _ (hs hx))

end Vacuum.Cap
