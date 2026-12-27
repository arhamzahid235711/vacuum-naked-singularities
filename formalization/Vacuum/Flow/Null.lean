module

public import Vacuum.Flow.Commute

/-!
# Propagation of the null constraint from a regular initial cut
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

def ConnectionOn (g : Vec → Bilinear) (e : (ℝ × Y) ≃L[ℝ] Vec) (u₀ δ a b : ℝ)
    (S : Set Y) (Γ : ℝ → Y → Symbol Vec) :=
  ∀ z ∈ strip a b S, Compatible g (chart e u₀ δ z) (Γ z.1 z.2)

structure Initial (g : Vec → Bilinear) (e : (ℝ × Y) ≃L[ℝ] Vec) (u₀ δ a : ℝ)
    (K : Set X) (p : X → Phase Y) : Prop where
  null : ∀ x ∈ K, g (path e u₀ δ a (p x)) (velocity e δ (p x)) (velocity e δ (p x)) = 0
  orth : ∀ x ∈ interior K, ∀ w, g (path e u₀ δ a (p x)) (velocity e δ (p x))
    (positionMap e (fderiv ℝ p x w)) = 0

variable {x : X}

theorem null (h : Bunch a b K R (equation e δ Γ) p Z)
    (ha : ∀ x ∈ K, Affine Γ e u₀ δ a b (fun t => Z t x))
    (hc : ConnectionOn g e u₀ δ a b S Γ) (hm : MapsTo project R S)
    (hn : Initial g e u₀ δ a K p)
    (ht : t ∈ Icc a b) (hx : x ∈ K) :
    g (path e u₀ δ t (Z t x)) (velocity e δ (Z t x)) (velocity e δ (Z t x)) = 0 := by
  let U := fun t => affineTangent e δ (Z t x)
  let f := fun t => g (path e u₀ δ t (Z t x)) (U t) (U t)
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) s := by
    intro s hs
    have hg := hc (s,(Z s x).1.1) ⟨hs,hm (h.mem hs hx)⟩
    have hp := path_derivative (h.solution x hx) hs u₀
    have hu := (ha _ hx _ hs).2.2.2
    exact hg.parallel hp hu hu
  have hz : f a = 0 := by
    unfold f U affineTangent
    rw [h.initial x hx]
    simp [hn.null x hx]
  have hs := (ha _ hx _ ht).1.ne'
  have hv : velocity e δ (Z t x) = (Z t x).2.2 • U t := (smul_inv_smul₀ hs _).symm
  rw [hv]
  have hh : f t = 0 := (preserve ht hd).trans hz
  unfold f at hh
  simp [hh]


theorem null_label (h : Bunch a b K R (equation e δ Γ) p Z)
    (ha : ∀ x ∈ K, Affine Γ e u₀ δ a b (fun t => Z t x))
    (hc : ConnectionOn g e u₀ δ a b S Γ) (hm : MapsTo project R S)
    (hn : Initial g e u₀ δ a K p)
    (ht : t ∈ Icc a b) (hx : x ∈ interior K) (hz : DifferentiableAt ℝ (Z t) x) (w : X) :
    g (path e u₀ δ t (Z t x)) (affineTangent e δ (Z t x))
      ((speedMap e).comp (fderiv ℝ (Z t) x) w +
        Γ t (Z t x).1.1 (velocity e δ (Z t x)) (screen e Z (t,x) w)) = 0 := by
  have hg := hc (t,(Z t x).1.1) ⟨ht,hm (h.mem ht (interior_subset hx))⟩
  have hp := path_label (e := e) (u₀ := u₀) (δ := δ) hz
  have hv := speed_label (e := e) (δ := δ) hz
  have hy : ∀ᶠ y in 𝓝 x, y ∈ K := mem_interior_iff_mem_nhds.mp hx
  have he := hg.angular (P := fun y => path e u₀ δ t (Z t y)) (V := fun y => velocity e δ (Z t y))
    (x := x) hp.differentiableAt hv.differentiableAt
    (hy.mono fun _ hw => null h ha hc hm hn ht hw) w
  rw [hp.fderiv,hv.fderiv] at he
  change g (path e u₀ δ t (Z t x)) _ _ = 0 at he
  unfold affineTangent
  rw [map_smul]
  change ((Z t x).2.2)⁻¹ • g _ _ _ = (0:ℝ)
  rw [he,smul_zero]

end Vacuum.Flow.Optical
