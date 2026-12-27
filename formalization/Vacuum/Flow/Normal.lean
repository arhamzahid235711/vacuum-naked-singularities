module

public import Vacuum.Flow.Null

/-!
# The angular Jacobi field stays orthogonal to the velocity

The equation is homogeneous for the affine tangent paired with
the fixed-time field. For the nonaffine velocity, a lapse factor
would have to be retained.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow.Optical

open Geometry Geometry.Lorentz


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {e : (ℝ × Y) ≃L[ℝ] Vec} {δ a b u₀ t r σ : ℝ} {Γ : ℝ → Y → Symbol Vec}
variable {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {S : Set Y} {R : Set (Phase Y)} {Z : ℝ → X → Phase Y}
  {A : ι → ℝ → X → Phase Y} {p : X → Phase Y} {P : ι → X → Phase Y}
  {G : ι → ℝ → Y → Symbol Vec} {n : ℕ}
  {L : Set X} {T : Set (ℝ × X)} {b₀ : X → Fin 2 → X}
  {g : Vec → Bilinear} {M : ι → Lorentz} {D₀ : Set Vec}

variable [CompleteSpace Y] {x : X}

theorem orthogonal (h : Bunch a b K R (equation e δ Γ) p Z)
    (ha : ∀ x ∈ K, Affine Γ e u₀ δ a b (fun t => Z t x))
    (hc : ConnectionOn g e u₀ δ a b S Γ) (hm : MapsTo project R S)
    (hn : Initial g e u₀ δ a K p)
    (hf : Field a b R (equation e δ Γ)) (hr : IsCompact R) (hv : Convex ℝ R)
    (hp : ∀ x ∈ K, DifferentiableAt ℝ p x)
    (ht : t ∈ Icc a b) (hx : x ∈ interior K) (w : X) :
    g (path e u₀ δ t (Z t x)) (velocity e δ (Z t x)) (screen e Z (t,x) w) = 0 := by
  have hk := interior_subset hx
  obtain ⟨hz,h0,hj⟩ := h.differentiate (ht.1.trans ht.2) hf hr hv hx
    (hp _ hk).hasFDerivAt
  let U := fun t => affineTangent e δ (Z t x)
  let J := fun t => screen e Z (t,x) w
  let f := fun t => g (path e u₀ δ t (Z t x)) (U t) (J t)
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) s := by
    intro s hs
    have hg := hc (s,(Z s x).1.1) ⟨hs,hm (h.mem hs hk)⟩
    have hd := path_derivative (h.solution x hk) hs u₀
    have hu := (ha _ hk _ hs).2.2.2
    have he := screen_time h hf hk hs hj w
    have ha' := hg.along hd hu he
    have hn' := null_label h ha hc hm hn hs hx (hz s hs) w
    simp at ha' hn'
    exact hn' ▸ ha'
  have hz' : f a = 0 := by
    change g (path e u₀ δ a (Z a x)) (affineTangent e δ (Z a x))
      (positionMap e (fderiv ℝ (Z a) x w)) = 0
    rw [h0,h.initial _ hk]
    simp [affineTangent,hn.orth _ hx w]
  have hs := (ha _ hk _ ht).1.ne'
  have hu : velocity e δ (Z t x) = (Z t x).2.2 • U t := (smul_inv_smul₀ hs _).symm
  rw [hu]
  have hh : f t = 0 := (preserve ht hd).trans hz'
  unfold f J at hh
  simp [hh]

end Vacuum.Flow.Optical
