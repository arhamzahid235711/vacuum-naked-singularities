module

public import Vacuum.Cap.ConnectionVariation

/-! Strong convergence of the connection and curvature on classical
patches, followed by passage of the genuine tensor equation Ric = 0.
This argument is local to the regular side of the front. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Classical

open Geometry Filter Topology

local instance : NormedAddCommGroup Lorentz.Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Lorentz.Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

variable {M : ℕ → Lorentz} {L : Lorentz} {k : ℕ} {x : Vec} {y : ℕ → Vec}

theorem connection (h : Classical M L k) (hk : 1 ≤ k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => (M n).Γ (y n)) atTop (𝓝 (L.Γ x)) := by
  refine column_limit (E := Vec →L[ℝ] Vec) fun i => column_limit (E := Vec) fun j => ?_
  have hc := Lorentz.christoffel_at (p := Lorentz.jet L.g x) (L.g_equiv hx)
    (continuousAt_const (y := axis i)) (continuousAt_const (y := axis j))
  simp only [← Lorentz.christoffel_chart]
  exact hc.tendsto.comp (h.lifted hk hx hy)

theorem inverse (h : Classical M L k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => (M n).sharp (y n)) atTop (𝓝 (L.sharp x)) := by
  have hc : ContinuousAt ContinuousLinearMap.inverse (L.g x) := by
    obtain ⟨e,he⟩ := L.g_equiv hx
    rw [he]
    exact (contDiffAt_map_inverse (n := 1) e).continuousAt
  exact hc.tendsto.comp (h.values hx hy)

theorem second_entry (h : Classical M L k) (hk : 2 ≤ k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) (u a b c : Vec) :
    Tendsto (fun n => fderiv ℝ (fderiv ℝ (M n).g) (y n) u a b c) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ L.g) x u a b c)) := by
  have hu := eval_limit (E := Vec) (F := Lorentz.Tri) (h.second hk hx hy)
    (tendsto_const_nhds (x := u))
  have ha := eval_limit (E := Vec) (F := Bilinear) hu (tendsto_const_nhds (x := a))
  exact eval_limit (eval_limit ha tendsto_const_nhds) tendsto_const_nhds

theorem lower_variation (h : Classical M L k) (hk : 2 ≤ k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) (u a b : Vec) :
    Tendsto (fun n => (M n).g (y n) (D u (M n).Γ (y n) a b)) atTop
      (𝓝 (L.g x (D u L.Γ x a b))) := by
  refine column_limit fun c => ?_
  rw [differentiated_koszul hx]
  have hs := h.second_entry hk hx hy u
  have hb := ((hs a b (axis c)).add (hs b a (axis c))).sub (hs (axis c) a b)
  have hdg := eval_limit (E := Vec) (F := Bilinear) (h.first (by omega) hx hy)
    (tendsto_const_nhds (x := u))
  have hΓ := eval_limit (eval_limit (h.connection (by omega) hx hy)
    (tendsto_const_nhds (x := a))) (tendsto_const_nhds (x := b))
  have hw := eval_limit (eval_limit hdg hΓ) (tendsto_const_nhds (x := axis c))
  refine ((hb.const_mul (1/2 : ℝ)).sub hw).congr' ?_
  filter_upwards [h.in_domain hx hy] with n hn using
    (differentiated_koszul hn u a b (axis c)).symm

theorem variation (h : Classical M L k) (hk : 2 ≤ k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) (u a b : Vec) :
    Tendsto (fun n => D u (M n).Γ (y n) a b) atTop (𝓝 (D u L.Γ x a b)) := by
  have H := eval_limit (h.inverse hx hy) (h.lower_variation hk hx hy u a b)
  rw [L.sharp_lower hx] at H
  refine H.congr' ?_
  filter_upwards [h.in_domain hx hy] with n hn using (M n).sharp_lower hn _

theorem curvature (h : Classical M L k) (hk : 2 ≤ k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) (a b c : Vec) :
    Tendsto (fun n => (M n).R (y n) a b c) atTop (𝓝 (L.R x a b c)) := by
  have hh (v : Vec) := eval_limit (h.connection (by omega) hx hy)
    (tendsto_const_nhds (x := v))
  have aa := eval_limit (hh a) (eval_limit (hh b) (tendsto_const_nhds (x := c)))
  have bb := eval_limit (hh b) (eval_limit (hh a) (tendsto_const_nhds (x := c)))
  exact (((h.variation hk hx hy a b c).sub (h.variation hk hx hy b a c)).add aa).sub bb

theorem ricci (h : Classical M L k) (hk : 2 ≤ k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) (b c : Vec) :
    Tendsto (fun n => (M n).ric (y n) b c) atTop (𝓝 (L.ric x b c)) := by
  apply tendsto_finsetSum
  exact fun i _ => tendsto_pi_nhds.mp (h.curvature hk hx hy (axis i) b c) i

theorem vacuum (h : Classical M L k) (hk : 2 ≤ k)
    (hv : ∀ᶠ n in atTop, (M n).IsVacuum) : L.IsVacuum := by
  intro x hx b c
  have ht := h.ricci hk hx (tendsto_const_nhds (x := x)) b c
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.inside,hv] with n hn hvn using (hvn x (hn hx) b c).symm

end Vacuum.Cap.Classical
