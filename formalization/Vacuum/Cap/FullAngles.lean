module

public import Vacuum.Cap.AngularJets

/-!
# Closed annular estimates for every finite stereographic coordinate

A point of the angular unit circle, including a point at which the
working square merely touches it, can occur in both closed sets in
the proof of Twin.full. We keep the full transverse derivatives
there without assuming a bound on a larger working square.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology

def band (a b : ℝ) : Set Vec :=
  {x | x 1 ∈ Icc (1:ℝ) 2 ∧ x 0/x 1 ∈ Icc a b}

theorem band_disk {a b : ℝ} {x : Vec} (h : x ∈ band a b) (hd : angles x ∈ disk) :
    x ∈ RatioBand.strip a b :=
  RatioBand.strip_iff.mpr ⟨h.1,h.2,⟨hd.1 0,hd.2 0⟩,⟨hd.1 1,hd.2 1⟩⟩

structure Twin (M N : ℕ → Lorentz) (E F : ℕ → Tetrad) (a b B : ℝ) (n k : ℕ) : Prop where
  left : AnnularTail M E a b B n k
  right : AnnularTail N F a b B n k
  bonds : ∀ᶠ j in atTop, ∀ x ∈ band a b, joined (M j) (N j) (E j) (F j) (x 0) (x 1)

namespace Twin

variable {M N : ℕ → Lorentz} {E F : ℕ → Tetrad} {a b B : ℝ} {n k : ℕ} {K : Set Vec}
  (h : Twin M N E F a b B n k)
include h

theorem other : Twin N M F E a b B n k :=
  ⟨h.right,h.left,h.bonds.mono fun _ hj _ hx => Switch.reverse (hj _ hx)⟩

theorem crossing : ∀ᶠ j in atTop, ∀ x ∈ band a b, angles x ∈ punctured →
    TransitionAt (M j) (N j) (E j) (F j) changeChart changePhase x := by
  filter_upwards [h.bonds] with j hj x hx hy
  simpa only [place_angles] using hj _ hx _ hy

theorem ordinary (hc : IsCompact K) (hs : K ⊆ band a b) (hz : ∀ x ∈ K, x 0 ≠ 0)
    (hd : ∀ x ∈ K, angles x ∈ disk) : Coordinates M E (k+1) K := by
  have he : K ⊆ RatioBand.strip a b := fun _ hx => band_disk (hs hx) (hd _ hx)
  exact ⟨h.left.metric hc he hz,h.left.frame hc he hz⟩

theorem outer (hc : IsCompact K) (hs : K ⊆ band a b) (hz : ∀ x ∈ K, x 0 ≠ 0)
    (hd : ∀ x ∈ K, 1 ≤ angularSize x) : Coordinates M E (k+1) K := by
  have hx : ∀ x ∈ K, angles x ∈ punctured := fun _ hy => zero_lt_one.trans_le (hd _ hy)
  have hK := hc.image_of_continuousOn
    (show ContinuousOn changeChart K from fun _ hy =>
      (chart_smooth (hx _ hy) 0).continuousAt.continuousWithinAt)
  have he : changeChart '' K ⊆ band a b := by
    rintro _ ⟨x,hy,rfl⟩
    simpa only [band,mem_ofPred_eq,change_u,change_v] using hs hy
  have hn : ∀ x ∈ changeChart '' K, x 0 ≠ 0 := by
    rintro _ ⟨x,hy,rfl⟩
    rw [change_u]
    exact hz _ hy
  have hi : ∀ x ∈ changeChart '' K, angles x ∈ disk := by
    rintro _ ⟨x,hy,rfl⟩
    rw [change_angles]
    exact disk_of_sq ((radialSq_invert (hx _ hy)).trans_le (inv_le_one_of_one_le₀ (hd _ hy)))
  exact Coordinates.angular hc hx (h.other.ordinary hK he hn hi)
    (h.crossing.mono fun _ hj _ hy => hj _ (hs hy) (hx _ hy))

theorem full (hc : IsCompact K) (hs : K ⊆ band a b) (hz : ∀ x ∈ K, x 0 ≠ 0) :
    Coordinates M E (k+1) K := by
  have hl := hc.inter_right (isClosed_le size_continuous (continuous_const (y:=(1:ℝ))))
  have hr := hc.inter_right (isClosed_le (continuous_const (y:=(1:ℝ))) size_continuous)
  have ha := h.ordinary hl (fun _ hy => hs hy.1) (fun _ hy => hz _ hy.1)
    (fun _ hy => disk_of_sq hy.2)
  have hb := h.outer hr (fun _ hy => hs hy.1) (fun _ hy => hz _ hy.1) (fun _ hy => hy.2)
  refine (ha.glue hb).restrict ?_
  intro x hy
  exact (le_total (angularSize x) 1).imp (fun t => ⟨hy,t⟩) (fun t => ⟨hy,t⟩)

end Twin
end Vacuum.Cap
