module

public import Vacuum.Cap.Metric
public import Vacuum.Geometry.MetricLimit

/-! First and second variations of the chart metric at moving points.
No connection or curvature convergence enters the premises. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

local instance : NormedAddCommGroup Lorentz.Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Lorentz.Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

theorem dEntry {L : Lorentz} {x : Vec} (hx : x ∈ L.domain) (i j : Fin 4) (a : Vec) :
    D a (entry L i j) x = D a L.g x (axis i) (axis j) :=
  D_apply₂_const a (L.g_diff hx) (axis i) (axis j)

theorem ddEntry {L : Lorentz} {x : Vec} (hx : x ∈ L.domain)
    (i j : Fin 4) (a b : Vec) :
    D a (D b (entry L i j)) x =
      fderiv ℝ (fderiv ℝ L.g) x a b (axis i) (axis j) := by
  have he : D b (entry L i j) =ᶠ[𝓝 x]
      (fun z => D b L.g z (axis i) (axis j)) :=
    (L.isOpen.eventually_mem hx).mono fun _ hz => dEntry hz i j b
  rw [D_congr he a, D_apply₂_const a (D_diff b (L.regular x hx))]
  have hd := ((L.regular x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  rw [show D b L.g = (fun z => fderiv ℝ L.g z b) by rfl, D_apply_const a hd]
  rfl

namespace Classical

variable {M : ℕ → Lorentz} {L : Lorentz} {k : ℕ} {x : Vec} {y : ℕ → Vec}

theorem first (h : Classical M L k) (hk : 1 ≤ k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => fderiv ℝ (M n).g (y n)) atTop (𝓝 (fderiv ℝ L.g x)) := by
  refine column_limit (E := Bilinear) fun a => tensor_limit fun i j => ?_
  have hb := h.component hx hy i j (w := [a]) hk
  simp only [jet_cons,jet_nil,dEntry hx] at hb
  refine hb.congr' ?_
  filter_upwards [h.in_domain hx hy] with n hn using dEntry hn i j (axis a)

theorem second (h : Classical M L k) (hk : 2 ≤ k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => fderiv ℝ (fderiv ℝ (M n).g) (y n))
      atTop (𝓝 (fderiv ℝ (fderiv ℝ L.g) x)) := by
  refine column_limit (E := Lorentz.Tri) fun a => column_limit (E := Bilinear) fun b => tensor_limit fun i j => ?_
  have hb := h.component hx hy i j (w := [a,b]) hk
  simp only [jet_cons,jet_nil] at hb
  rw [ddEntry hx] at hb
  refine hb.congr' ?_
  filter_upwards [h.in_domain hx hy] with n hn using ddEntry hn i j (axis a) (axis b)

theorem lifted (h : Classical M L k) (hk : 1 ≤ k) (hx : x ∈ L.domain)
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => Lorentz.jet (M n).g (y n)) atTop (𝓝 (Lorentz.jet L.g x)) :=
  (h.values hx hy).prodMk_nhds (h.first hk hx hy)

end Classical

end Vacuum.Cap
